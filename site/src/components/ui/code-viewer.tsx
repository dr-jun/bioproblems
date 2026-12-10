import { useMemo, useState } from "react";
import { Check, Copy, FileCode2 } from "lucide-react";
import { Button } from "./button";
import { cn } from "@/lib/utils";

type CodeLang = "lean" | "python" | "json" | "shell";

const LEAN_KW = new Set([
  "import", "open", "namespace", "end", "section", "variable", "theorem", "lemma",
  "def", "structure", "class", "instance", "where", "by", "have", "let", "in",
  "fun", "match", "with", "if", "then", "else", "forall", "exists", "Prop", "Type",
  "private", "noncomputable", "abbrev", "inductive", "set_option", "sorry", "exact",
  "intro", "intros", "refine", "apply", "rw", "simp", "linarith", "nlinarith",
  "ring", "positivity", "calc", "obtain", "rcases", "constructor", "use", "ext",
  "show", "from", "suffices", "aesop", "omega", "norm_num", "field_simp", "fun_prop",
]);

const PY_KW = new Set([
  "import", "from", "as", "def", "return", "if", "elif", "else", "for", "in",
  "while", "with", "try", "except", "raise", "assert", "class", "True", "False",
  "None", "and", "or", "not", "lambda", "pass", "yield",
]);

function highlightLine(line: string, lang: CodeLang): React.ReactNode {
  if (lang === "shell") return line;

  if (lang === "lean") {
    const commentIdx = line.indexOf("--");
    const codePart = commentIdx >= 0 ? line.slice(0, commentIdx) : line;
    const commentPart = commentIdx >= 0 ? line.slice(commentIdx) : "";
    const parts = codePart.split(/(\b[A-Za-z_][A-Za-z0-9_']*\b|\b\d+(?:\.\d+)?\b)/g);
    return (
      <>
        {parts.map((tok, idx) => {
          if (!tok) return null;
          if (LEAN_KW.has(tok)) return <span key={idx} className="tok-kw">{tok}</span>;
          if (/^\d/.test(tok)) return <span key={idx} className="tok-num">{tok}</span>;
          if (/^[A-Z][A-Za-z0-9_]*$/.test(tok)) return <span key={idx} className="tok-type">{tok}</span>;
          return tok;
        })}
        {commentPart && <span className="tok-com">{commentPart}</span>}
      </>
    );
  }

  if (lang === "python") {
    const commentIdx = line.indexOf("#");
    const codePart = commentIdx >= 0 ? line.slice(0, commentIdx) : line;
    const commentPart = commentIdx >= 0 ? line.slice(commentIdx) : "";
    const parts = codePart.split(/("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|\b[A-Za-z_][A-Za-z0-9_]*\b|\b\d+(?:\.\d+)?\b)/g);
    return (
      <>
        {parts.map((tok, idx) => {
          if (!tok) return null;
          if (tok.startsWith('"') || tok.startsWith("'")) return <span key={idx} className="tok-str">{tok}</span>;
          if (PY_KW.has(tok)) return <span key={idx} className="tok-kw">{tok}</span>;
          if (/^\d/.test(tok)) return <span key={idx} className="tok-num">{tok}</span>;
          return tok;
        })}
        {commentPart && <span className="tok-com">{commentPart}</span>}
      </>
    );
  }

  if (lang === "json") {
    const parts = line.split(/("(?:[^"\\]|\\.)*"\s*:|"(?:[^"\\]|\\.)*"|\btrue\b|\bfalse\b|\bnull\b|-?\d+(?:\.\d+)?)/g);
    return parts.map((tok, idx) => {
      if (!tok) return null;
      if (tok.startsWith('"') && tok.trimEnd().endsWith(":")) {
        return <span key={idx} className="tok-kw">{tok}</span>;
      }
      if (tok.startsWith('"')) return <span key={idx} className="tok-str">{tok}</span>;
      if (/^(true|false|null)$/.test(tok)) return <span key={idx} className="tok-type">{tok}</span>;
      if (/^-?\d/.test(tok)) return <span key={idx} className="tok-num">{tok}</span>;
      return tok;
    });
  }

  return line;
}

export function CodeViewer({
  code,
  lang = "lean",
  filename,
  maxHeight = 520,
  copyLabel = "Copy",
  copiedLabel = "Copied",
  className,
}: {
  code: string;
  lang?: CodeLang;
  filename?: string;
  maxHeight?: number;
  copyLabel?: string;
  copiedLabel?: string;
  className?: string;
}) {
  const [copied, setCopied] = useState(false);
  const lines = useMemo(() => code.replace(/\n$/, "").split("\n"), [code]);

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(code);
      setCopied(true);
      setTimeout(() => setCopied(false), 1600);
    } catch {
      setCopied(false);
    }
  };

  return (
    <div
      className={cn(
        "bio-equation-well overflow-hidden rounded-lg",
        className
      )}
    >
      <div className="flex h-9 items-center justify-between border-b border-border/60 px-3">
        <div className="flex min-w-0 items-center gap-2 font-mono text-[11.5px] text-muted-foreground">
          <FileCode2 className="size-3.5 shrink-0" />
          <span className="truncate">{filename || lang}</span>
          <span className="text-border">·</span>
          <span className="shrink-0 tabular-nums">{lines.length} lines</span>
        </div>
        <Button variant="ghost" size="xs" onClick={handleCopy}>
          {copied ? <Check className="size-3 text-success" /> : <Copy className="size-3" />}
          <span>{copied ? copiedLabel : copyLabel}</span>
        </Button>
      </div>
      <div
        className="scrollbar-thin overflow-auto py-2.5"
        style={{ maxHeight }}
      >
        <pre className="sg-code m-0 min-w-max px-3">
          {lines.map((line, i) => (
            <div key={i} className="flex hover:bg-accent/50">
              <span
                aria-hidden="true"
                className="mr-4 w-9 shrink-0 select-none text-right text-[11px] text-muted-foreground/55 tabular-nums"
              >
                {i + 1}
              </span>
              <span className="whitespace-pre text-foreground/92">
                {highlightLine(line, lang)}
              </span>
            </div>
          ))}
        </pre>
      </div>
    </div>
  );
}
