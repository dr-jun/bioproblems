import { useMemo, useState } from "react";
import { AlertTriangle, Check, CheckCircle2, Copy, Download, ExternalLink } from "lucide-react";
import type { Discipline, Lang, SiteConfig } from "@/types";
import { cn } from "@/lib/utils";
import { Button, ButtonLink } from "./ui/button";
import { CodeViewer } from "./ui/code-viewer";

interface ProposeViewProps {
  disciplines: Discipline[];
  site: SiteConfig;
  lang: Lang;
}

function slugify(input: string): string {
  return input
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-+|-+$/g, "")
    .slice(0, 64);
}

const INPUT_CLS =
  "h-8.5 w-full rounded-lg border px-2.5 text-[13px] text-foreground placeholder:text-muted-foreground outline-none";
const TEXTAREA_CLS =
  "w-full rounded-lg border px-2.5 py-2 text-[13px] text-foreground placeholder:text-muted-foreground outline-none resize-y";

export function ProposeView({ disciplines, site, lang }: ProposeViewProps) {
  const [title, setTitle] = useState("");
  const [titleKo, setTitleKo] = useState("");
  const [customSlug, setCustomSlug] = useState("");
  const [discipline, setDiscipline] = useState(disciplines[0]?.id || "oncology");
  const [crossDiscs, setCrossDiscs] = useState<string[]>([]);
  const [citation, setCitation] = useState("");
  const [authors, setAuthors] = useState("");
  const [year, setYear] = useState("2026");
  const [sourceUrl, setSourceUrl] = useState("");
  const [targetRef, setTargetRef] = useState("");
  const [bioContext, setBioContext] = useState("");
  const [mathStmt, setMathStmt] = useState("");
  const [equations, setEquations] = useState("");
  const [openQ, setOpenQ] = useState("");
  const [witness, setWitness] = useState("");
  const [handle, setHandle] = useState("");
  const [difficulty, setDifficulty] = useState("75");
  const [copied, setCopied] = useState(false);

  const slug = useMemo(
    () => (customSlug.trim() ? slugify(customSlug) : slugify(title) || "new-biomedical-problem"),
    [customSlug, title]
  );

  const today = new Date().toISOString().slice(0, 10);

  const record = useMemo(() => {
    const arxivMatch = sourceUrl.match(/arxiv\.org\/abs\/([0-9]+\.[0-9]+)/i);
    const doiMatch = sourceUrl.match(/doi\.org\/(10\.\S+)/i);
    const eqList = equations
      .split("\n")
      .map((s) => s.trim())
      .filter(Boolean);
    const authorList = authors
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);

    return {
      id: slug,
      title: title.trim() || "Untitled Biomedical Open Problem",
      title_ko: titleKo.trim() || title.trim() || "미해결 의료·바이오 난제",
      discipline,
      cross_disciplines: crossDiscs.filter((d) => d !== discipline),
      status: "open",
      verification_tier: "open",
      difficulty: Math.min(100, Math.max(1, Number(difficulty) || 75)),
      source: {
        citation: citation.trim() || "Author et al. (Year), Paper Title",
        authors: authorList.length ? authorList : ["Author Name"],
        year: Number(year) || 2026,
        doi: doiMatch ? doiMatch[1] : null,
        arxiv: arxivMatch ? arxivMatch[1] : null,
        url: sourceUrl.trim() || "https://arxiv.org/abs/0000.00000",
        target_ref: targetRef.trim() || "Conjecture / Equation reference",
      },
      biological_context:
        bioContext.trim() || "Explain the biological or clinical significance of this problem.",
      biological_context_ko:
        bioContext.trim() || "이 문제의 생물학적·임상적 의미를 설명합니다.",
      mathematical_statement:
        mathStmt.trim() || "State the precise mathematical formulation.",
      equations: eqList,
      open_question: openQ.trim() || "State the exact open conjecture or question to settle.",
      open_question_ko: openQ.trim() || "해결해야 할 핵심 미해결 질문을 기재합니다.",
      non_vacuity: {
        checked: Boolean(witness.trim()),
        witness_summary: witness.trim() || "Describe a concrete parameter regime satisfying hypotheses.",
      },
      artifacts: {
        lean_statement: null,
        lean_reductions: [],
        lean_proofs: [],
        certificate_script: null,
        certificate_json: null,
      },
      reduction_tree: [
        {
          id: "root",
          parent: null,
          label: openQ.trim() || title.trim() || "Open research target",
          label_ko: titleKo.trim() || openQ.trim() || "미해결 핵심 목표",
          status: "open",
          tier: "open",
          artifact: null,
          note: `Proposed via ${site.domain} workbench.`,
        },
      ],
      contributors: [{ handle: handle.trim().replace(/^@/, "") || "your-github-handle", role: "curator" }],
      provenance: {
        kind: "original",
        note: `Proposed directly via ${site.domain}/propose.`,
      },
      created_at: today,
      updated_at: today,
    };
  }, [
    slug, title, titleKo, discipline, crossDiscs, difficulty, citation, authors, year,
    sourceUrl, targetRef, bioContext, mathStmt, equations, openQ, witness, handle, today, site.domain,
  ]);

  const validationIssues = useMemo(() => {
    const errs: string[] = [];
    if (title.trim().length < 5)
      errs.push(lang === "ko" ? "영문 제목(5자 이상)이 필요합니다." : "English title (≥ 5 chars) required.");
    if (!sourceUrl.trim().startsWith("https://"))
      errs.push(lang === "ko" ? "출처 URL은 https:// 로 시작해야 합니다." : "Source URL must start with https://.");
    if (bioContext.trim().length < 20)
      errs.push(lang === "ko" ? "생물학적·임상적 의미(20자 이상)를 입력하세요." : "Biological context (≥ 20 chars) required.");
    if (mathStmt.trim().length < 20)
      errs.push(lang === "ko" ? "수학적 정식화(20자 이상)를 입력하세요." : "Mathematical statement (≥ 20 chars) required.");
    if (openQ.trim().length < 15)
      errs.push(lang === "ko" ? "핵심 미해결 질문(15자 이상)을 입력하세요." : "Open question (≥ 15 chars) required.");
    return errs;
  }, [title, sourceUrl, bioContext, mathStmt, openQ, lang]);

  const jsonString = useMemo(() => JSON.stringify(record, null, 2) + "\n", [record]);

  const toggleCross = (id: string) => {
    setCrossDiscs((prev) =>
      prev.includes(id) ? prev.filter((x) => x !== id) : [...prev, id]
    );
  };

  const handleCopy = async () => {
    await navigator.clipboard.writeText(jsonString);
    setCopied(true);
    setTimeout(() => setCopied(false), 1800);
  };

  const handleDownload = () => {
    const blob = new Blob([jsonString], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `${slug}.json`;
    a.click();
    URL.revokeObjectURL(url);
  };

  const githubIssueUrl = useMemo(() => {
    const issueTitle = `[Problem Proposal] ${record.title} (${record.discipline})`;
    const body = [
      `Proposed via ${site.url}/propose`,
      "",
      `- **Problem ID**: \`${record.id}\``,
      `- **Discipline**: \`${record.discipline}\``,
      `- **Source**: ${record.source.url}`,
      `- **Target Ref**: ${record.source.target_ref}`,
      "",
      "```json",
      jsonString.trim(),
      "```",
    ].join("\n");
    return `${site.repoUrl}/issues/new?title=${encodeURIComponent(issueTitle)}&body=${encodeURIComponent(body)}`;
  }, [record, jsonString, site]);

  return (
    <main className="mx-auto max-w-[1320px] space-y-5 px-4 py-6 sm:px-6">
      <div>
        <div className="mb-1.5 inline-flex items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
          <span className="size-1.5 rounded-full" style={{ backgroundColor: "var(--brand)" }} />
          {lang === "ko" ? "논문 → 바이오 스키마 빌더" : "Paper-to-Schema Biomedical Builder"}
        </div>
        <h1 className="text-2xl font-semibold tracking-tight text-foreground sm:text-3xl">
          {lang === "ko" ? "신규 바이오 난제 제안 빌더" : "Propose a Biomedical Open Problem"}
        </h1>
        <p className="mt-1.5 max-w-3xl text-[13.5px] leading-relaxed text-muted-foreground">
          {lang === "ko"
            ? "Git 없이도 아래 양식을 채우면 스키마에 맞는 problems/<slug>.json 파일이 실시간 생성되며, 원클릭 다운로드 또는 GitHub 이슈로 바로 제출할 수 있습니다."
            : "Generate a schema-valid problems/<slug>.json record directly in the browser — download for a Pull Request or open a pre-filled GitHub Issue in one click."}
        </p>
      </div>

      <div className="grid grid-cols-1 gap-4 lg:grid-cols-2">
        {/* Form Card */}
        <section className="bg-card space-y-3.5 rounded-xl p-5">
          <h2 className="text-[13px] font-semibold tracking-wide text-foreground uppercase">
            {lang === "ko" ? "1. 난제 메타데이터 입력" : "1. Biomedical Problem Record"}
          </h2>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "영문 제목 *" : "English Title *"}
            </span>
            <input
              data-slot="input"
              className={INPUT_CLS}
              value={title}
              onChange={(e) => setTitle(e.target.value)}
              placeholder="e.g., Global stability threshold in tumour-macrophage polarization"
            />
          </label>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "국문 제목 (선택)" : "Korean Title (optional)"}
            </span>
            <input
              data-slot="input"
              className={INPUT_CLS}
              value={titleKo}
              onChange={(e) => setTitleKo(e.target.value)}
              placeholder="예: 종양-대식세포 분극화 모형의 전역 안정 경계"
            />
          </label>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "주분류 (12분과 중 1개) *" : "Primary Discipline (1 of 12) *"}
              </span>
              <select
                data-slot="native-select"
                className={INPUT_CLS}
                value={discipline}
                onChange={(e) => setDiscipline(e.target.value)}
              >
                {disciplines.map((d) => (
                  <option key={d.id} value={d.id}>
                    {lang === "ko" ? `${d.ko} (${d.en})` : d.en}
                  </option>
                ))}
              </select>
            </label>

            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "슬러그 ID (자동생성)" : "Slug ID (auto)"}
              </span>
              <input
                data-slot="input"
                className={cn(INPUT_CLS, "font-mono text-[12px]")}
                value={customSlug}
                onChange={(e) => setCustomSlug(e.target.value)}
                placeholder={slug}
              />
            </label>
          </div>

          <div className="space-y-1.5">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "연관 분과 태그 (선택)" : "Cross-Disciplines (optional)"}
            </span>
            <div className="flex flex-wrap gap-1.5">
              {disciplines
                .filter((d) => d.id !== discipline)
                .map((d) => {
                  const active = crossDiscs.includes(d.id);
                  return (
                    <button
                      type="button"
                      key={d.id}
                      onClick={() => toggleCross(d.id)}
                      className={cn(
                        "h-6.5 rounded-md px-2 text-[11.5px] transition-colors outline-none cursor-pointer",
                        active
                          ? "glass-chosen font-medium text-foreground"
                          : "border border-border/70 text-muted-foreground hover:bg-accent hover:text-foreground"
                      )}
                    >
                      {lang === "ko" ? d.ko : d.en}
                    </button>
                  );
                })}
            </div>
          </div>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "원 논문 URL (DOI / arXiv https://) *" : "Primary Paper URL (https://) *"}
            </span>
            <input
              data-slot="input"
              className={INPUT_CLS}
              value={sourceUrl}
              onChange={(e) => setSourceUrl(e.target.value)}
              placeholder="https://arxiv.org/abs/2501.00000 or https://doi.org/10...."
            />
          </label>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-[2fr_1fr]">
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "논문 서지 인용 *" : "Citation *"}
              </span>
              <input
                data-slot="input"
                className={INPUT_CLS}
                value={citation}
                onChange={(e) => setCitation(e.target.value)}
                placeholder="Smith et al. (2025), J. Math. Biol."
              />
            </label>
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "출판 연도" : "Year"}
              </span>
              <input
                data-slot="input"
                type="number"
                className={INPUT_CLS}
                value={year}
                onChange={(e) => setYear(e.target.value)}
              />
            </label>
          </div>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "저자 (쉼표 구분)" : "Authors (comma-separated)"}
              </span>
              <input
                data-slot="input"
                className={INPUT_CLS}
                value={authors}
                onChange={(e) => setAuthors(e.target.value)}
                placeholder="A. Smith, B. Lee"
              />
            </label>
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "추측·수식 번호 *" : "Conjecture / Eq. Ref *"}
              </span>
              <input
                data-slot="input"
                className={INPUT_CLS}
                value={targetRef}
                onChange={(e) => setTargetRef(e.target.value)}
                placeholder="Conjecture 4.1 / Eq. (12)"
              />
            </label>
          </div>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "생물학적·임상적 의미 *" : "Biological / Clinical Significance *"}
            </span>
            <textarea
              data-slot="textarea"
              className={TEXTAREA_CLS}
              rows={3}
              value={bioContext}
              onChange={(e) => setBioContext(e.target.value)}
              placeholder="Why does solving this problem matter biologically or clinically?"
            />
          </label>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "수학적 정식화 *" : "Mathematical Statement *"}
            </span>
            <textarea
              data-slot="textarea"
              className={TEXTAREA_CLS}
              rows={3}
              value={mathStmt}
              onChange={(e) => setMathStmt(e.target.value)}
              placeholder="Precise PDE/ODE/stochastic/algebraic statement and parameter regime."
            />
          </label>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "핵심 방정식 (줄바꿈 구분)" : "Key Equations (one per line)"}
            </span>
            <textarea
              data-slot="textarea"
              className={cn(TEXTAREA_CLS, "font-mono text-[12px]")}
              rows={2}
              value={equations}
              onChange={(e) => setEquations(e.target.value)}
              placeholder="du/dt = D Δu + f(u, v)"
            />
          </label>

          <label className="block space-y-1">
            <span className="text-[12px] font-medium text-foreground/85">
              {lang === "ko" ? "핵심 미해결 질문 *" : "Open Question *"}
            </span>
            <textarea
              data-slot="textarea"
              className={TEXTAREA_CLS}
              rows={2}
              value={openQ}
              onChange={(e) => setOpenQ(e.target.value)}
              placeholder="What exact claim must be proved or disproved?"
            />
          </label>

          <div className="grid grid-cols-1 gap-3 sm:grid-cols-[2fr_1fr_1fr]">
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "비공허성 예시 메모" : "Non-Vacuity Witness"}
              </span>
              <input
                data-slot="input"
                className={INPUT_CLS}
                value={witness}
                onChange={(e) => setWitness(e.target.value)}
                placeholder="Admissible parameter point..."
              />
            </label>
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "GitHub 핸들" : "GitHub Handle"}
              </span>
              <input
                data-slot="input"
                className={INPUT_CLS}
                value={handle}
                onChange={(e) => setHandle(e.target.value)}
                placeholder="your-handle"
              />
            </label>
            <label className="block space-y-1">
              <span className="text-[12px] font-medium text-foreground/85">
                {lang === "ko" ? "난이도(1-100)" : "Difficulty"}
              </span>
              <input
                data-slot="input"
                type="number"
                min={1}
                max={100}
                className={INPUT_CLS}
                value={difficulty}
                onChange={(e) => setDifficulty(e.target.value)}
              />
            </label>
          </div>
        </section>

        {/* Live Schema Preview Card */}
        <section className="bg-card flex flex-col rounded-xl p-5">
          <h2 className="mb-3 text-[13px] font-semibold tracking-wide text-foreground uppercase">
            {lang === "ko"
              ? `2. 실시간 스키마 검증 & 미리보기`
              : `2. Live Schema Check & Preview`}
          </h2>

          {validationIssues.length > 0 ? (
            <div className="glass-panel mb-3 rounded-lg p-3 text-[12.5px]">
              <div
                className="flex items-center gap-2 font-medium"
                style={{ color: "var(--tier-l3)" }}
              >
                <AlertTriangle className="size-3.5 shrink-0" />
                <span>
                  {lang === "ko"
                    ? `필수 항목 ${validationIssues.length}건 남음`
                    : `${validationIssues.length} required field(s) remaining`}
                </span>
              </div>
              <ul className="mt-1.5 list-disc space-y-0.5 pl-5 text-muted-foreground">
                {validationIssues.map((msg, i) => (
                  <li key={i}>{msg}</li>
                ))}
              </ul>
            </div>
          ) : (
            <div className="glass-panel mb-3 flex items-center gap-2 rounded-lg p-3 text-[12.5px]">
              <CheckCircle2 className="size-4 shrink-0" style={{ color: "var(--tier-l1)" }} />
              <span className="text-foreground">
                {lang === "ko"
                  ? "스키마 필수 검증 통과 — 바로 다운로드하거나 GitHub 이슈로 제출할 수 있습니다."
                  : "Schema checks passed — ready to download or submit via GitHub Issue / PR."}
              </span>
            </div>
          )}

          <div className="flex-1">
            <CodeViewer
              code={jsonString}
              lang="json"
              filename={`problems/${slug}.json`}
              maxHeight={560}
              copyLabel={lang === "ko" ? "복사" : "Copy"}
              copiedLabel={lang === "ko" ? "복사됨" : "Copied"}
            />
          </div>

          <div className="mt-4 flex flex-wrap items-center gap-2">
            <Button variant="default" onClick={handleDownload}>
              <Download className="size-3.5" />
              <span>{lang === "ko" ? `${slug}.json 다운로드` : `Download ${slug}.json`}</span>
            </Button>
            <Button variant="outline" onClick={handleCopy}>
              {copied ? <Check className="size-3.5" /> : <Copy className="size-3.5" />}
              <span>{copied ? (lang === "ko" ? "복사됨" : "Copied") : lang === "ko" ? "JSON 복사" : "Copy JSON"}</span>
            </Button>
            <ButtonLink variant="outline" href={githubIssueUrl} target="_blank" rel="noreferrer">
              <span>{lang === "ko" ? "GitHub 이슈 제출" : "Submit via GitHub Issue"}</span>
              <ExternalLink className="size-3" />
            </ButtonLink>
          </div>
        </section>
      </div>
    </main>
  );
}
