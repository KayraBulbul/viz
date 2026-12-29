#!/usr/bin/env python3
"""A language server for the tests of viz: it answers call hierarchy requests
from the JSON file named on its command line.

The file maps "prepare:LINE:CHARACTER" (the 0-based position of the request) to
the items of textDocument/prepareCallHierarchy, and "outgoingCalls:NAME" or
"incomingCalls:NAME" (the name of the item) to the calls. The value "silent"
leaves a request without an answer.
"""
import json
import sys

replies = json.load(open(sys.argv[1]))


def read():
    length = 0
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            return None
        line = line.strip()
        if not line:
            break
        if line.lower().startswith(b"content-length:"):
            length = int(line.split(b":")[1])
    return json.loads(sys.stdin.buffer.read(length))


def send(message):
    body = json.dumps(message).encode()
    sys.stdout.buffer.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
    sys.stdout.buffer.flush()


while True:
    message = read()
    if message is None or message.get("method") == "exit":
        break
    if "id" not in message:
        continue
    method, params = message["method"], message.get("params") or {}
    if method == "initialize":
        result = {"capabilities": {"callHierarchyProvider": True, "textDocumentSync": 1}}
    elif method == "textDocument/prepareCallHierarchy":
        position = params["position"]
        result = replies.get("prepare:%d:%d" % (position["line"], position["character"]))
    elif method in ("callHierarchy/outgoingCalls", "callHierarchy/incomingCalls"):
        result = replies.get(method.split("/")[1] + ":" + params["item"]["name"])
    else:
        result = None
    if result != "silent":
        send({"jsonrpc": "2.0", "id": message["id"], "result": result})
