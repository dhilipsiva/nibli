set positional-arguments
set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --justfile workflow.just --list

# Run a recipe from the project's Justfile in its development shell.
task recipe *args:
    @case "$1" in paper-*) shell=paper ;; release-*) shell=release ;; *) shell=default ;; esac; \
      exec nix develop ".#$shell" --command just --justfile Justfile -- "$@"

check: (task "check")

test: (task "test")

test-engine: (task "test-engine")

ci: (task "ci")

ci-all: (task "ci-all")

build-host: (task "build-host")

build-wasm: (task "build-wasm")

run: (task "run")

run-native: (task "run-native")

docs: (task "docs")

docs-serve: (task "docs-serve")

ui port="8080": (task "ui" port)

# Build the native engine.
build: (task "build-native")
