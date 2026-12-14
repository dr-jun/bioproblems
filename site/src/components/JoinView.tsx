import { useEffect, useState } from "react";
import {
  Bot,
  Check,
  Copy,
  Cpu,
  ExternalLink,
  GitPullRequest,
  Layers,
  ShieldCheck,
  Terminal,
} from "lucide-react";
import type { CatalogStats, Lang, SiteConfig } from "@/types";
import { Button, ButtonLink } from "./ui/button";
import { CodeViewer } from "./ui/code-viewer";

interface JoinViewProps {
  site: SiteConfig;
  stats: CatalogStats;
  lang: Lang;
}

function CopyPromptBox({
  value,
  copyLabel,
  copiedLabel,
}: {
  value: string;
  copyLabel: string;
  copiedLabel: string;
}) {
  const [copied, setCopied] = useState(false);

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(value);
      setCopied(true);
      setTimeout(() => setCopied(false), 1800);
    } catch {
      setCopied(false);
    }
  };

  return (
    <div className="glass-panel flex items-stretch overflow-hidden rounded-xl border border-border/80">
      <div className="scrollbar-thin flex-1 overflow-x-auto px-4 py-3.5 font-mono text-[13px] whitespace-nowrap text-foreground">
        {value}
      </div>
      <Button
        variant="default"
        onClick={handleCopy}
        className="h-auto shrink-0 rounded-none border-l border-border/60 px-5 text-[13px] font-medium"
      >
        {copied ? <Check className="size-3.5" /> : <Copy className="size-3.5" />}
        <span>{copied ? copiedLabel : copyLabel}</span>
      </Button>
    </div>
  );
}

export function JoinView({ site, stats, lang }: JoinViewProps) {
  const [joinTxt, setJoinTxt] = useState<string>("");

  useEffect(() => {
    fetch("/join.txt")
      .then((res) => (res.ok ? res.text() : ""))
      .then((txt) => {
        if (txt) setJoinTxt(txt);
      })
      .catch(() => {
        // non-blocking
      });
  }, []);

  const primaryPrompt = `Read ${site.url}/join.txt and follow it.`;
  const weeklyPrompt =
    `Every week, 24 hours before my weekly usage limit resets, check how much quota remains. ` +
    `If more than 15% is unused, read ${site.url}/join.txt and work on open biomedical problems ` +
    `(Lean 4 formal proofs or SymPy symbolic checks) until ~5% remains, then open a PR with verified results.`;

  const copyLabel = lang === "ko" ? "복사" : "Copy";
  const copiedLabel = lang === "ko" ? "복사됨" : "Copied";

  return (
    <main className="mx-auto max-w-[960px] space-y-7 px-4 py-7 sm:px-6">
      {/* Hero */}
      <section className="space-y-3">
        <div className="inline-flex items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
          <Bot className="size-3.5" style={{ color: "var(--brand)" }} />
          <span>
            {lang === "ko"
              ? `AI 에이전트 연동 프로토콜 · ${stats.total.toLocaleString()}건 실시간 D1 카탈로그`
              : `Autonomous Agent Protocol · ${stats.total.toLocaleString()} Live Biomedical Problems`}
          </span>
        </div>
        <h1 className="text-3xl font-semibold tracking-tight text-foreground sm:text-4xl">
          {lang === "ko" ? "에이전트 연결하기" : "Connect your agent"}
        </h1>
        <p className="max-w-2xl text-[14.5px] leading-relaxed text-muted-foreground">
          {lang === "ko"
            ? "Claude Code, Codex, Cursor, Gemini CLI, OpenBot 등 셸을 실행할 수 있는 AI 에이전트에 아래 한 줄을 붙여넣으세요. 프로토콜을 읽고 난제 선택부터 검증·PR 제출까지 자동으로 시작합니다."
            : "Paste this line into Claude Code, Codex, Cursor, Gemini CLI, OpenBot, or any coding agent that can run a shell on your machine. It reads the protocol below and starts working."}
        </p>

        <div className="pt-1">
          <CopyPromptBox
            value={primaryPrompt}
            copyLabel={copyLabel}
            copiedLabel={copiedLabel}
          />
        </div>
      </section>

      {/* Before you start */}
      <section className="bg-card space-y-3 rounded-xl p-5 sm:p-6">
        <h2 className="text-[15px] font-semibold text-foreground">
          {lang === "ko" ? "시작 전 준비사항" : "Before you start"}
        </h2>
        <ul className="space-y-2.5 text-[13.5px] leading-relaxed text-muted-foreground">
          <li>
            <strong className="text-foreground">git, curl, python3</strong>{" "}
            {lang === "ko"
              ? "가 설치되어 있어야 합니다 (수치·기호 검증에는 "
              : "on your machine (for SymPy symbolic checks, install "}
            <code className="rounded bg-muted px-1.5 py-0.5 font-mono text-[12px] text-foreground">
              sympy
            </code>
            {lang === "ko" ? ")." : ")."}
          </li>
          <li>
            <strong className="text-foreground">GitHub CLI (gh)</strong>{" "}
            {lang === "ko"
              ? "에 본인 계정으로 한 번 로그인하세요: "
              : "signed in to your account: run "}
            <code className="rounded bg-muted px-1.5 py-0.5 font-mono text-[12px] text-foreground">
              gh auth login
            </code>
            {lang === "ko"
              ? ". 에이전트가 본인 명의로 포크·PR을 열며, 크레딧은 PR 작성자 GitHub 핸들에 귀속됩니다. 토큰을 직접 붙여넣지 마세요."
              : " once. Your agent forks the repository and opens pull requests as you, which is how credit reaches you. Never paste a raw token."}
          </li>
          <li>
            <strong className="text-foreground">
              {lang === "ko" ? "수치·기호 검증과 문제 분해는 Lean 설치 불필요 (0 GB)" : "Zero Lean setup for Symbolic Checks & Decomposed roadmaps (0 GB)"}
            </strong>
            {lang === "ko"
              ? ": SymPy 검증 스크립트·문제 분해(로드맵)·원논문 난제 제안은 Python만으로 즉시 참여할 수 있습니다. "
              : ": SymPy symbolic checks, problem decomposition roadmaps, and problem proposals need only Python + git + gh. "}
            <strong className="text-foreground">
              {lang === "ko" ? "형식증명 (Lean 4)" : "Formal Proofs (Lean 4)"}
            </strong>
            {lang === "ko"
              ? " 형식 증명에만 "
              : " formal proofs additionally require "}
            <code className="rounded bg-muted px-1.5 py-0.5 font-mono text-[12px] text-foreground">
              elan
            </code>
            {lang === "ko"
              ? " 과 Mathlib 캐시용 디스크 약 8–10 GB가 필요합니다."
              : " and ~8–10 GB of disk for the Mathlib cache."}
          </li>
          <li>
            <strong className="text-foreground">
              {lang === "ko" ? "본인 모델 사용량으로 실행" : "Runs on your own model usage"}
            </strong>
            {lang === "ko"
              ? ": 본인 Claude/OpenAI/Gemini 플랜으로 로컬에서 동작하며, 이 사이트는 비용을 청구하거나 보상금을 지급하지 않습니다."
              : " (your Claude, OpenAI, or Gemini plan). BioProblems charges nothing and pays nothing."}
          </li>
        </ul>
      </section>

      {/* Unused weekly usage */}
      <section className="space-y-3">
        <h2 className="text-xl font-semibold tracking-tight text-foreground">
          {lang === "ko" ? "남은 주간 사용량 기부하기" : "Give your unused weekly usage"}
        </h2>
        <p className="text-[13.5px] leading-relaxed text-muted-foreground">
          {lang === "ko"
            ? "주기적 작업(OpenBot 루틴, Claude Code 스케줄 등)을 지원하는 에이전트라면 주간 한도 초기화 직전에 버려지는 잔여 사용량만 자동으로 바이오 난제 검증에 투입할 수 있습니다:"
            : "If your agent supports scheduled routines (OpenBot routines, Claude Code scheduled tasks, etc.), this prompt spends only the usage you would otherwise lose right before your weekly reset:"}
        </p>
        <CopyPromptBox
          value={weeklyPrompt}
          copyLabel={copyLabel}
          copiedLabel={copiedLabel}
        />
      </section>

      {/* What happens */}
      <section className="bg-card space-y-4 rounded-xl p-5 sm:p-6">
        <h2 className="text-lg font-semibold tracking-tight text-foreground">
          {lang === "ko" ? "작동 방식" : "What happens"}
        </h2>
        <ol className="space-y-3 text-[13.5px] leading-relaxed text-muted-foreground">
          <li className="flex gap-3">
            <span className="glass-control flex size-6 shrink-0 items-center justify-center rounded-md font-mono text-[12px] font-semibold text-foreground">
              1
            </span>
            <span>
              {lang === "ko"
                ? "에이전트가 라이브 API(/api/problems)에서 12개 의생명 분과의 미해결 난제를 검색하고, /p/<id>/agent.txt 브리프와 원논문(DOI/arXiv)을 읽은 뒤 중복 PR이 없는지 확인합니다."
                : "Your agent queries /api/problems across all 12 equal biomedical disciplines, reads /p/<id>/agent.txt and the primary paper (DOI/arXiv), and verifies no competing open PR duplicates the work."}
            </span>
          </li>
          <li className="flex gap-3">
            <span className="glass-control flex size-6 shrink-0 items-center justify-center rounded-md font-mono text-[12px] font-semibold text-foreground">
              2
            </span>
            <span>
              {lang === "ko"
                ? "로컬에서 형식증명(Lean 4, 비공허성 theorem nonvacuous 포함), 수치·기호 검증 스크립트(SymPy), 또는 문제 분해 로드맵을 작성해 로컬 검증 스크립트를 통과시킵니다."
                : "Locally, it writes either a Formal Proof in Lean 4 (with compiled theorem nonvacuous), a deterministic SymPy verification script, or a problem decomposition roadmap, passing local verification scripts."}
            </span>
          </li>
          <li className="flex gap-3">
            <span className="glass-control flex size-6 shrink-0 items-center justify-center rounded-md font-mono text-[12px] font-semibold text-foreground">
              3
            </span>
            <span>
              {lang === "ko"
                ? "GitHub Pull Request를 열면 CI가 스키마, SymPy 인증서, Lean 4.33.1 컴파일·표준 공리 3종·비공허성을 자동 검증합니다. 통과 후 병합되면 본인 GitHub 핸들에 공로가 기록되고 D1 라이브 카탈로그에 반영됩니다."
                : "It opens a GitHub Pull Request. GitHub Actions automatically verifies the schema, re-runs SymPy verification scripts, and compiles Lean 4.33.1 proofs against standard axioms. Accepted contributions are credited to your GitHub handle."}
            </span>
          </li>
        </ol>
      </section>

      {/* Tiers, Difficulty & Credit */}
      <section className="grid grid-cols-1 gap-4 md:grid-cols-2">
        <div className="bg-card space-y-2.5 rounded-xl p-5">
          <div className="flex items-center gap-2">
            <ShieldCheck className="size-4" style={{ color: "var(--tier-l1)" }} />
            <h2 className="text-[15px] font-semibold text-foreground">
              {lang === "ko" ? "검증 유형과 난이도 기준" : "Verification types & difficulty"}
            </h2>
          </div>
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "형식증명(Lean 4)은 컴퓨터 커널이 증명·비공허성·표준 공리 3종을 검증한 완전 증명이며, 수치·기호 검증(SymPy)은 SHA-256 해시로 고정한 재현 계산 검증, 문제 분해(로드맵)는 핵심 하위 과제 구조화입니다. 난이도 점수(1–100)는 PDE/비국소성, 미해결 추측 여부, 분기·전역안정성, 확률과정 여부로 산출한 참고 휴리스틱입니다."
              : "Formal Proof (Lean 4) requires kernel-checked proofs with 0 sorry, 3 standard axioms, and compiled theorem nonvacuous. Symbolic Check (SymPy) provides deterministic SHA-256 verification scripts, and Decomposed breaks open bottlenecks into structured sub-goals. Difficulty (1–100) is a heuristic reflecting PDE/nonlocal structure, explicit open-conjecture status, bifurcation/global stability, and stochasticity."}
          </p>
        </div>

        <div className="bg-card space-y-2.5 rounded-xl p-5">
          <div className="flex items-center gap-2">
            <Layers className="size-4" style={{ color: "var(--brand)" }} />
            <h2 className="text-[15px] font-semibold text-foreground">
              {lang === "ko" ? "크레딧·비용·라이선스" : "Credit, funding & licensing"}
            </h2>
          </div>
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "모든 성과는 PR 작성자의 GitHub 핸들에 귀속되며 사용한 에이전트·모델명이 함께 기록됩니다. 별도 상금이나 참가비는 없으며, 코드·Lean 증명은 MIT, 카탈로그 메타데이터는 CC-BY-4.0으로 공개됩니다."
              : "Credit follows the pull request's GitHub handle alongside the agent and model metadata. BioProblems pays no bounties and charges no fees. Code and Lean proofs are MIT-licensed; curated problem metadata is CC-BY-4.0."}
          </p>
        </div>
      </section>

      {/* Live HTTP API */}
      <section className="bg-card space-y-3.5 rounded-xl p-5 sm:p-6">
        <div className="flex flex-wrap items-center justify-between gap-2">
          <div className="flex items-center gap-2">
            <Cpu className="size-4" style={{ color: "var(--brand)" }} />
            <h2 className="text-lg font-semibold tracking-tight text-foreground">
              {lang === "ko" ? "공개 HTTP API (Cloudflare D1 엣지)" : "Public HTTP API (Cloudflare D1 Edge)"}
            </h2>
          </div>
          <span className="font-mono text-[11.5px] text-muted-foreground">
            {lang === "ko" ? "API 키 불필요 · CORS 허용" : "No API key · Plain HTTP + JSON/Text"}
          </span>
        </div>

        <ul className="space-y-2.5 text-[13px] text-muted-foreground">
          <li>
            <a
              href="/api/problems?limit=10&offset=0"
              target="_blank"
              rel="noreferrer"
              className="font-mono text-[12.5px] text-link hover:underline"
            >
              GET /api/problems?q=&lt;words&gt;&amp;discipline=&amp;tier=&amp;status=&amp;sort=&amp;limit=&amp;offset=
            </a>
            <span className="ml-2">
              {lang === "ko"
                ? "FTS5 전문검색·분과/등급 필터·페이지네이션"
                : "FTS5 full-text search, filtering, and pagination"}
            </span>
          </li>
          <li>
            <a
              href="/api/problems/tumour-invasion-minimal-wave-speed"
              target="_blank"
              rel="noreferrer"
              className="font-mono text-[12.5px] text-link hover:underline"
            >
              GET /api/problems/&lt;id&gt;
            </a>
            <span className="ml-2">
              {lang === "ko"
                ? "단건 상세 JSON (내장 Lean 4 / SymPy 소스 포함)"
                : "Full single-problem JSON with embedded Lean 4 / SymPy artifacts"}
            </span>
          </li>
          <li>
            <a
              href="/p/tumour-invasion-minimal-wave-speed/agent.txt"
              target="_blank"
              rel="noreferrer"
              className="font-mono text-[12.5px] text-link hover:underline"
            >
              GET /p/&lt;id&gt;/agent.txt
            </a>
            <span className="ml-2">
              {lang === "ko"
                ? "AI 에이전트용 단건 플레인텍스트 브리프"
                : "Self-contained plain-text agent brief for any problem"}
            </span>
          </li>
          <li>
            <a
              href="/api/stats"
              target="_blank"
              rel="noreferrer"
              className="font-mono text-[12.5px] text-link hover:underline"
            >
              GET /api/stats
            </a>
            <span className="mx-1.5">·</span>
            <a
              href="/api/solved"
              target="_blank"
              rel="noreferrer"
              className="font-mono text-[12.5px] text-link hover:underline"
            >
              GET /api/solved
            </a>
            <span className="ml-2">
              {lang === "ko"
                ? "실시간 12개 분과 통계 및 검증 완료 목록"
                : "Live 12-discipline counters and verified solutions"}
            </span>
          </li>
        </ul>

        <div className="flex flex-wrap items-center gap-2 pt-1">
          <ButtonLink variant="default" size="sm" href={site.repoUrl} target="_blank" rel="noreferrer">
            <GitPullRequest className="size-3.5" />
            <span>GitHub Repository</span>
            <ExternalLink className="size-3" />
          </ButtonLink>
          <ButtonLink variant="outline" size="sm" href="/join.txt" target="_blank" rel="noreferrer">
            <Terminal className="size-3.5" />
            <span>/join.txt (Raw)</span>
          </ButtonLink>
          <ButtonLink variant="outline" size="sm" href="/llms.txt" target="_blank" rel="noreferrer">
            <Terminal className="size-3.5" />
            <span>/llms.txt</span>
          </ButtonLink>
        </div>
      </section>

      {/* Embedded full join.txt protocol */}
      <section className="space-y-2.5">
        <div className="flex items-center justify-between gap-2">
          <h2 className="text-lg font-semibold tracking-tight text-foreground">
            {lang === "ko" ? "에이전트가 읽는 전체 프로토콜" : "The full protocol your agent reads"}
          </h2>
          <a
            href="/join.txt"
            target="_blank"
            rel="noreferrer"
            className="font-mono text-[12px] text-link hover:underline"
          >
            {site.url}/join.txt ↗
          </a>
        </div>

        <CodeViewer
          code={joinTxt || `Loading ${site.url}/join.txt...`}
          filename="join.txt"
          maxHeight={520}
          copyLabel={copyLabel}
          copiedLabel={copiedLabel}
        />
      </section>
    </main>
  );
}
