import { useMemo, useState } from "react";
import type { Discipline, Lang, SiteConfig } from "../types";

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
    <main className="container section">
      <div style={{ maxWidth: 980 }}>
        <h1 style={{ fontFamily: "var(--font-serif)", fontSize: 34, margin: "0 0 8px" }}>
          {lang === "ko" ? "신규 바이오 난제 제안 빌더" : "Propose a Biomedical Open Problem"}
        </h1>
        <p style={{ color: "var(--ink-muted)", marginBottom: 22 }}>
          {lang === "ko"
            ? "Git 없이도 아래 양식을 채우면 스키마에 맞는 problems/<slug>.json 파일이 자동 생성되며, 원클릭 다운로드 또는 GitHub 이슈로 바로 제출할 수 있습니다."
            : "Fill out this form to generate a schema-valid problems/<slug>.json record — download it for a Pull Request or open a pre-filled GitHub Issue directly from your browser."}
        </p>

        <div className="workbench-grid">
          <div className="panel" style={{ marginBottom: 0 }}>
            <h2>{lang === "ko" ? "1. 난제 메타데이터 입력" : "1. Problem Details"}</h2>
            <div className="form-stack">
              <label className="form-field">
                <span>{lang === "ko" ? "영문 제목 *" : "English Title *"}</span>
                <input
                  className="search-input"
                  value={title}
                  onChange={(e) => setTitle(e.target.value)}
                  placeholder="e.g., Global stability threshold in tumour-macrophage polarization"
                />
              </label>

              <label className="form-field">
                <span>{lang === "ko" ? "국문 제목 (선택)" : "Korean Title (optional)"}</span>
                <input
                  className="search-input"
                  value={titleKo}
                  onChange={(e) => setTitleKo(e.target.value)}
                  placeholder="예: 종양-대식세포 분극화 모형의 전역 안정 경계"
                />
              </label>

              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
                <label className="form-field">
                  <span>{lang === "ko" ? "주분류 (12분과 중 1개) *" : "Primary Discipline (1 of 12) *"}</span>
                  <select
                    className="select-input"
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

                <label className="form-field">
                  <span>{lang === "ko" ? "슬러그 ID (자동생성)" : "Slug ID (auto)"}</span>
                  <input
                    className="search-input"
                    value={customSlug}
                    onChange={(e) => setCustomSlug(e.target.value)}
                    placeholder={slug}
                  />
                </label>
              </div>

              <div className="form-field">
                <span>{lang === "ko" ? "연관 분과 태그 (선택)" : "Cross-Disciplines (optional)"}</span>
                <div className="discipline-bar" style={{ marginBottom: 0, marginTop: 4 }}>
                  {disciplines
                    .filter((d) => d.id !== discipline)
                    .map((d) => (
                      <button
                        type="button"
                        key={d.id}
                        className={`code-tab ${crossDiscs.includes(d.id) ? "active" : ""}`}
                        onClick={() => toggleCross(d.id)}
                      >
                        {lang === "ko" ? d.ko : d.en}
                      </button>
                    ))}
                </div>
              </div>

              <label className="form-field">
                <span>{lang === "ko" ? "원 논문 URL (DOI / arXiv https://) *" : "Primary Paper URL (https://) *"}</span>
                <input
                  className="search-input"
                  value={sourceUrl}
                  onChange={(e) => setSourceUrl(e.target.value)}
                  placeholder="https://arxiv.org/abs/2501.00000 or https://doi.org/10...."
                />
              </label>

              <div style={{ display: "grid", gridTemplateColumns: "2fr 1fr", gap: 10 }}>
                <label className="form-field">
                  <span>{lang === "ko" ? "논문 서지 인용 *" : "Citation *"}</span>
                  <input
                    className="search-input"
                    value={citation}
                    onChange={(e) => setCitation(e.target.value)}
                    placeholder="Smith et al. (2025), J. Math. Biol."
                  />
                </label>
                <label className="form-field">
                  <span>{lang === "ko" ? "출판 연도" : "Year"}</span>
                  <input
                    className="search-input"
                    value={year}
                    onChange={(e) => setYear(e.target.value)}
                    type="number"
                  />
                </label>
              </div>

              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10 }}>
                <label className="form-field">
                  <span>{lang === "ko" ? "저자 (쉼표 구분)" : "Authors (comma-separated)"}</span>
                  <input
                    className="search-input"
                    value={authors}
                    onChange={(e) => setAuthors(e.target.value)}
                    placeholder="A. Smith, B. Lee"
                  />
                </label>
                <label className="form-field">
                  <span>{lang === "ko" ? "추측·수식 번호 *" : "Conjecture / Eq. Ref *"}</span>
                  <input
                    className="search-input"
                    value={targetRef}
                    onChange={(e) => setTargetRef(e.target.value)}
                    placeholder="Conjecture 4.1 / Eq. (12)"
                  />
                </label>
              </div>

              <label className="form-field">
                <span>{lang === "ko" ? "생물학적·임상적 의미 *" : "Biological / Clinical Significance *"}</span>
                <textarea
                  className="search-input"
                  rows={3}
                  value={bioContext}
                  onChange={(e) => setBioContext(e.target.value)}
                  placeholder="Why does solving this problem matter biologically or clinically?"
                />
              </label>

              <label className="form-field">
                <span>{lang === "ko" ? "수학적 정식화 *" : "Mathematical Statement *"}</span>
                <textarea
                  className="search-input"
                  rows={3}
                  value={mathStmt}
                  onChange={(e) => setMathStmt(e.target.value)}
                  placeholder="Precise PDE/ODE/stochastic/algebraic statement and parameter regime."
                />
              </label>

              <label className="form-field">
                <span>{lang === "ko" ? "핵심 방정식 (줄바꿈 구분)" : "Key Equations (one per line)"}</span>
                <textarea
                  className="search-input"
                  rows={2}
                  value={equations}
                  onChange={(e) => setEquations(e.target.value)}
                  placeholder="du/dt = D Δu + f(u, v)"
                />
              </label>

              <label className="form-field">
                <span>{lang === "ko" ? "핵심 미해결 질문 *" : "Open Question *"}</span>
                <textarea
                  className="search-input"
                  rows={2}
                  value={openQ}
                  onChange={(e) => setOpenQ(e.target.value)}
                  placeholder="What exact claim must be proved or disproved?"
                />
              </label>

              <div style={{ display: "grid", gridTemplateColumns: "2fr 1fr 1fr", gap: 10 }}>
                <label className="form-field">
                  <span>{lang === "ko" ? "비공허성 예시 메모" : "Non-Vacuity Witness"}</span>
                  <input
                    className="search-input"
                    value={witness}
                    onChange={(e) => setWitness(e.target.value)}
                    placeholder="Admissible parameter point..."
                  />
                </label>
                <label className="form-field">
                  <span>{lang === "ko" ? "GitHub 핸들" : "GitHub Handle"}</span>
                  <input
                    className="search-input"
                    value={handle}
                    onChange={(e) => setHandle(e.target.value)}
                    placeholder="your-handle"
                  />
                </label>
                <label className="form-field">
                  <span>{lang === "ko" ? "난이도(1-100)" : "Difficulty"}</span>
                  <input
                    className="search-input"
                    type="number"
                    min={1}
                    max={100}
                    value={difficulty}
                    onChange={(e) => setDifficulty(e.target.value)}
                  />
                </label>
              </div>
            </div>
          </div>

          <div className="panel" style={{ marginBottom: 0, display: "flex", flexDirection: "column" }}>
            <h2>
              {lang === "ko"
                ? `2. 실시간 스키마 검증 & 미리보기 (problems/${slug}.json)`
                : `2. Live Schema Check & Preview (problems/${slug}.json)`}
            </h2>

            {validationIssues.length > 0 ? (
              <div
                style={{
                  background: "var(--warn-bg)",
                  border: "1px solid #fcd34d",
                  borderRadius: 8,
                  padding: "10px 12px",
                  marginBottom: 12,
                  fontSize: 13,
                  color: "var(--warn)",
                }}
              >
                <strong>
                  {lang === "ko"
                    ? `필수 항목 ${validationIssues.length}건 남음:`
                    : `${validationIssues.length} required field(s) remaining:`}
                </strong>
                <ul style={{ margin: "6px 0 0", paddingLeft: 18 }}>
                  {validationIssues.map((msg, i) => (
                    <li key={i}>{msg}</li>
                  ))}
                </ul>
              </div>
            ) : (
              <div className="nonvacuity-box" style={{ marginTop: 0, marginBottom: 12 }}>
                <strong>✓</strong>
                <div>
                  {lang === "ko"
                    ? "스키마 필수 검증 통과 — 바로 다운로드하거나 GitHub 이슈로 제출할 수 있습니다."
                    : "Schema checks passed — ready to download or submit via GitHub Issue / PR."}
                </div>
              </div>
            )}

            <pre className="code-block" style={{ flex: 1, maxHeight: 540 }}>
              {jsonString}
            </pre>

            <div className="detail-actions">
              <button type="button" className="btn-primary" onClick={handleDownload}>
                {lang === "ko" ? `${slug}.json 다운로드` : `Download ${slug}.json`}
              </button>
              <button type="button" className="btn-secondary" onClick={handleCopy}>
                {copied ? (lang === "ko" ? "복사됨" : "Copied") : lang === "ko" ? "JSON 복사" : "Copy JSON"}
              </button>
              <a
                className="btn-secondary"
                href={githubIssueUrl}
                target="_blank"
                rel="noreferrer"
              >
                {lang === "ko" ? "GitHub 이슈로 제출 ↗" : "Submit via GitHub Issue ↗"}
              </a>
            </div>
          </div>
        </div>
      </div>
    </main>
  );
}
