// Starts `gocube lsp` and lets VS Code talk to it. The checking is all in there.
const { execFile } = require('child_process');
const fs = require('fs');
const os = require('os');
const path = require('path');
const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

const exe = process.platform === 'win32' ? 'gocube.exe' : 'gocube';
let client;

function isFile(file) {
  try {
    return fs.statSync(file).isFile();
  } catch {
    return false;
  }
}

function goEnv() {
  return new Promise((resolve) => {
    execFile('go', ['env', 'GOBIN', 'GOPATH'], (err, out) => {
      const [bin, gopath] = err ? ['', ''] : out.split(/\r?\n/);
      resolve(bin || path.join((gopath || path.join(os.homedir(), 'go')).split(path.delimiter)[0], 'bin'));
    });
  });
}

// find returns the full path of the gocube program, or undefined.
async function find() {
  const set = vscode.workspace.getConfiguration('gocube').get('path');
  if (set) {
    return isFile(set) ? set : undefined;
  }
  const dirs = (process.env.PATH || '').split(path.delimiter).filter(path.isAbsolute);
  return [...dirs, await goEnv()].map((dir) => path.join(dir, exe)).find(isFile);
}

async function start() {
  const command = await find();
  if (!command) {
    const again = 'Try again';
    vscode.window
      .showErrorMessage(
        'gocube was not found. Run "go install ." in the folder with the checker, or set gocube.path.',
        again,
      )
      .then((choice) => choice === again && start());
    return;
  }
  const buildOnSave = vscode.workspace.getConfiguration('gocube').get('buildOnSave');
  client = new LanguageClient(
    'gocube',
    'gocube',
    { command, args: ['lsp'] },
    {
      documentSelector: [{ scheme: 'file', language: 'gocube' }],
      initializationOptions: { buildOnSave },
    },
  );
  await client.start();
}

async function stop() {
  const old = client;
  client = undefined;
  if (old) {
    await old.stop();
  }
}

exports.activate = async (context) => {
  const restart = async () => {
    await stop();
    await start();
  };
  context.subscriptions.push(
    vscode.commands.registerCommand('gocube.restart', restart),
    vscode.workspace.onDidChangeConfiguration((e) => e.affectsConfiguration('gocube') && restart()),
  );
  await start();
};

exports.deactivate = stop;
