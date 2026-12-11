/** Real bundled-WASM query, KB admission, and formalization regressions.
 * Build: nix develop --command dx build --platform web (from nibli-ui).
 * Run: node nibli-ui/tests/review-browser.mjs
 * Optional: PLAYWRIGHT_MODULE=/absolute/playwright/index.mjs,
 * BROWSER_EXECUTABLE=/path/to/chromium, NIBLI_UI_PUBLIC=/path/to/built/public.
 */
import assert from 'node:assert/strict';
import {createServer} from 'node:http';
import {readFile, mkdir} from 'node:fs/promises';
import {resolve, extname} from 'node:path';
import {fileURLToPath} from 'node:url';
const {chromium} = await import(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = resolve(fileURLToPath(new URL('../../target/dx/nibli-ui/debug/web/public', import.meta.url)));
const publicDir = process.env.NIBLI_UI_PUBLIC || root;
const mime = {'.html':'text/html', '.js':'text/javascript', '.wasm':'application/wasm', '.css':'text/css'};
const server = createServer(async (req,res)=>{
  const relative = decodeURIComponent(new URL(req.url, 'http://localhost').pathname);
  const path = resolve(publicDir, '.' + (relative === '/' ? '/index.html' : relative));
  if (!path.startsWith(publicDir + '/')) {res.writeHead(403).end();return;}
  try { const data = await readFile(path); res.writeHead(200, {'content-type':mime[extname(path)]||'application/octet-stream'}).end(data); }
  catch {res.writeHead(404).end();}
});
await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve));
const base = `http://127.0.0.1:${server.address().port}`;
const browser = await chromium.launch({headless:true, executablePath:process.env.BROWSER_EXECUTABLE});
const page = await browser.newPage({viewport:{width:1440,height:1000}});
page.setDefaultTimeout(10000);
const errors=[]; page.on('pageerror', e=>errors.push(String(e)));
const checks=[];
const expectText = async (locator, text)=>{await locator.filter({hasText:text}).first().waitFor();};
const top=page.locator('.main-row .col-tabs');
const query=page.locator('.query-row .col-tabs');
const output=page.locator('.output-entry');
const topTab=async name=>top.getByRole('button',{name:name==='nibli KR'? /^nibli KR/ : name,exact:name!=='nibli KR'}).click();
const qTab=async name=>query.getByRole('button',{name:name==='nibli KR'? /^nibli KR/ : name,exact:name!=='nibli KR'}).click();
const kb=()=>page.locator('#kb-kr-editor');
const qInput=()=>page.locator('#query-input');
const loadKbFile = async text => {
  await top.locator('#kb-file-input').setInputFiles({
    name: 'facts.nibli',
    mimeType: 'text/plain',
    buffer: Buffer.from(text),
  });
  await page.waitForFunction(expected => document.getElementById('kb-kr-editor')?.value === expected, text);
};
const run=async()=>query.getByRole('button',{name:'Query',exact:true}).click();
const result=async text=>{await expectText(page.locator('.output-result'),text);};
try {
  await page.goto(base);
  await page.locator('.app-shell').waitFor();
  await run();
  await result('TRUE');
  await qInput().press('Enter');
  await expectText(output.nth(1).locator('.output-result'), 'TRUE');
  checks.push('Query and Enter both run immediately on a fresh custom KB');

  await topTab('Back-translation');
  await top.locator('.back-translation__gloss').first().waitFor();
  assert.equal(await top.getByRole('button', {name: 'Use reviewed encoding'}).count(), 0);
  await topTab('Source');
  const source = top.locator('textarea');
  const original = await source.inputValue();
  await source.fill(original + ' ');
  await source.fill(original);
  assert.equal(await output.count(), 0);
  await run();
  await result('TRUE');
  checks.push('editing and restoring the source clears old results and allows a new query');

  await topTab('nibli KR');
  await kb().fill('dog(Rex).\ninvalid syntax here\ncat(Bel).');
  await qInput().fill('dog(Rex).');
  await run();
  await expectText(output.locator('.error-message'), 'KB not loaded: line 2');
  assert.equal(await output.locator('.output-result').count(), 0);
  checks.push('a bad middle line prevents a verdict even for a fact on the first line');

  await kb().fill('# no assertions\n');
  await qInput().press('Enter');
  await result('FALSE');
  await expectText(top.locator('.kb-status-summary'), 'Empty KB loaded');
  checks.push('Enter uses the edited KB and reports a comment-only KB as empty');

  await loadKbFile('dog(Rex).');
  await run();
  await result('TRUE');
  checks.push('a loaded KB file can be queried immediately');

  await topTab('Source');
  await source.fill('');
  await topTab('nibli KR');
  await kb().fill('dog(Rex).');
  await run();
  await result('TRUE');
  checks.push('handwritten KR runs directly with an empty source');
  await page.locator('.app-header__examples').selectOption('0');
  await result('TRUE');
  await page.locator('.app-header__examples').selectOption('custom');
  await run();
  await result('TRUE');
  await page.reload();
  await page.locator('.app-shell').waitFor();
  await run();
  await result('TRUE');
  checks.push('presets auto-run and custom KBs can be queried after switching back or reloading');
  // Mock the provider transport, while retaining the real formalizer, compiler,
  // semantic-status handling and async UI application path.
  let delayed = false, notifyRequest;
  const respond = (route,text)=>route.fulfill({status:200,contentType:'application/json',headers:{'access-control-allow-origin':'*'},body:JSON.stringify({choices:[{message:{content:text}}]})});
  await page.route('https://review-test.invalid/**',async route=>{
    if (delayed) { notifyRequest(route); return; }
    const body=route.request().postDataJSON();
    const judge=body.messages.some(message=>message.content?.includes('independent semantic auditor'));
    await respond(route,judge?'Looks fine to me.':'dog(Rex).');
  });
  await topTab('Source');await top.getByTitle('Configure LLM integration').click();
  await page.locator('.llm-provider-btn').filter({hasText:/^Custom$/}).click();
  await page.getByLabel('Base URL',{exact:true}).fill('https://review-test.invalid/v1');
  await page.getByLabel('Model',{exact:true}).fill('review-test');
  await page.getByRole('button',{name:'Save',exact:true}).click();
  await top.locator('textarea').fill('Rex is a dog.');await top.getByRole('button',{name:'Formalize',exact:true}).click();
  await expectText(top.locator('.query-hint'),'unavailable or unparseable');
  await qInput().fill('dog(Rex).');
  await run();
  await result('TRUE');
  checks.push('formalized KB is queryable directly and the unavailable meaning check is visible');
  await topTab('nibli KR');
  const loadedKb = 'cat(Rex).';
  await loadKbFile(loadedKb);
  await qInput().fill('cat(Rex).');
  await qTab('Source');
  const englishQuery = query.locator('textarea');
  const formalizeQuery = query.getByRole('button', {name: 'Formalize', exact: true});
  await englishQuery.fill('Rex is a dog.');
  await formalizeQuery.click();
  await qInput().waitFor();
  assert.equal(await qInput().inputValue(), 'dog(Rex).');
  assert.equal(await query.getByRole('button', {name: 'Use reviewed query', exact: true}).count(), 0);
  await run();
  await result('FALSE');
  assert.equal(await kb().inputValue(), loadedKb);
  await kb().fill('dog(Rex).');
  await qInput().press('Enter');
  await result('TRUE');
  checks.push('translated English claim uses the loaded KB on Query and the edited KB on Enter');

  await qTab('Source');
  await englishQuery.fill('Rex is a cat.');
  delayed=true;let arrived=new Promise(resolve=>{notifyRequest=resolve;});
  await formalizeQuery.click();let pending=await arrived;
  await qTab('nibli KR');
  await qInput().fill('cat(Rex).');
  await qInput().fill('dog(Rex).');
  delayed=false;await respond(pending,'cat(Rex).');
  await expectText(query.locator('.translate-error'), 'Discarded a stale query');
  assert.equal(await qInput().inputValue(), 'dog(Rex).');
  checks.push('late query formalization is discarded after a query edit and undo');
  await topTab('Source');await top.locator('textarea').fill('Rex is a cat.');
  delayed=true;arrived=new Promise(resolve=>{notifyRequest=resolve;});
  await top.getByRole('button',{name:'Formalize',exact:true}).click();pending=await arrived;
  await top.locator('textarea').fill('Rex is a bird.');
  await top.locator('textarea').fill('Rex is a cat.');
  delayed=false;await respond(pending,'cat(Rex).');
  await expectText(top.locator('.translate-error'),'Discarded a stale formalization');
  await topTab('nibli KR');assert.equal(await kb().inputValue(),'dog(Rex).');
  checks.push('late KB formalization is discarded after a source edit and undo');
  assert.deepEqual(errors,[]); console.log(JSON.stringify({checks,pageErrors:errors},null,2));
} catch (error) { await mkdir('/tmp/nibli-ui-browser',{recursive:true}); await page.screenshot({path:'/tmp/nibli-ui-browser/failure.png',fullPage:true}); console.error({checks,errors,body:await page.locator('body').innerText()}); throw error; } finally {await browser.close();await new Promise(resolve=>server.close(resolve));}
