# Lesson 8: .cube files in your editor

![VS Code showing a proof error](editor/vscode/proof-error.png)

## Install it in VS Code

1. Install the checker, in the folder with `main.go`:

   ```sh
   go install .
   ```

2. Build the extension, which needs Node.js: run `npm install && npm run package` in `editor/vscode/`. Then open the command palette in VS Code, pick **Extensions: Install from VSIX...**, and choose `editor/vscode/gocube.vsix`.
3. Open the folder and then `shop/basket.cube`.

If it says that `gocube` wasn't found, run step 1 again or set `gocube.path` in the settings. After you install a newer checker, run **gocube: Restart the language server**. On Windows, close VS Code before step 1, because Windows won't replace a program that is running.

## What you get

- **Proof errors while you type**, also before you save. You see all of them. Whatever builds on a broken proof gets a note that it wasn't checked.
- **Go errors in the same list.** These come once the proofs are fine, because Go can only read the file after erasing.
- **Hover** shows a declaration and its comment. On `CloseBox` and the other built-in names you get their meaning and what papers and Lean call them.
- **Go to definition**, also in another `.cube` file of the package.
- **Saving writes the Go**, if the package has no proof errors. So VS Code's Go extension sees your changes right away in ordinary `.go` files. `gocube.buildOnSave` turns that off.

## Try it

Open `examples/exercise6.cube`. The first exercise is red, and the second waits for it. Both turn clean when you've got them right.

## Another editor

The extension only draws colours and starts `gocube lsp`. That's a language server on stdin and stdout, so any editor that speaks the Language Server Protocol can use it. In Neovim 0.11 or later:

```lua
vim.filetype.add({ extension = { cube = 'gocube' } })
vim.lsp.config('gocube', { cmd = { 'gocube', 'lsp' }, filetypes = { 'gocube' }, root_markers = { 'go.mod' } })
vim.lsp.enable('gocube')
```

I haven't tested the Neovim lines.

## Limits

- There's no completion, renaming or formatting.
- Hover and go to definition know checked declarations, but not plain Go ones or local variables.
- Errors can show a recursive function as `(switch b { ... })` instead of by its name.
- A Go error marks its whole line, because erasing moves things about within a line.

## How it works

`analyse.go` checks a package without stopping at the first error, and asks Go's own type checker about the rest. `lsp.go` is the protocol. The extension in `editor/vscode/` is about 90 lines.
