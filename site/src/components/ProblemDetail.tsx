import { useEffect, useMemo, useState } from "react";
import {
  ArrowLeft,
  BookOpen,
  CheckCircle2,
  ExternalLink,
  GitPullRequest,
  Quote,
  Users,
} from "lucide-react";
import type { Discipline, Lang, ProblemDetailRecord, SiteConfig } from "@/types";
import { UI_TEXT } from "@/i18n";
import { cn } from "@/lib/utils";
import { ReductionTree } from "./ReductionTree";
import { CitationModal } from "./CitationModal";
import { Button, ButtonLink } from "./ui/button";
import { CodeViewer } from "./ui/code-viewer";
import {
  DisciplinePill,
  ProvenancePill,
  StatusPill,
  TierPill,
} from "./ui/tier-pill";

interface ProblemDetailProps {
  problemId: string;
  disciplines: Discipline[];
  site: SiteConfig;
  lang: Lang;
  onBack: () => void;
  onSelectDiscipline: (discId: string) => void;
}

type CodeTabKey = "proof" | "statement" | "cert_script" | "cert_json";

export function ProblemDetail({
  problemId,
  disciplines,
  site,
  lang,
  onBack,
  onSelectDiscipline,
}: ProblemDetailProps) {
  const t = UI_TEXT[lang];
  const [detail, setDetail] = useState<ProblemDetailRecord | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [activeTab, setActiveTab] = useState<CodeTabKey>("proof");
  const [showCite, setShowCite] = useState(false);

  const discMap = useMemo(
    () => new Map(disciplines.map((d) => [d.id, d])),
    [disciplines]
  );

  useEffect(() => {
    let cancelled = false;
    setDetail(null);
    setError(null);
    fetch(`/data/problems/${encodeURIComponent(problemId)}.json`)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<ProblemDetailRecord>;
      })
      .then((data) => {
        if (cancelled) return;
        setDetail(data);
        const emb = data.embedded_artifacts;
        if (emb.lean_proof_codes.length > 0) setActiveTab("proof");
        else if (emb.lean_statement_code) setActiveTab("statement");
        else if (emb.certificate_code) setActiveTab("cert_script");
        else if (emb.certificate_payload) setActiveTab("cert_json");
      })
      .catch((err) => {
        if (!cancelled) setError(String(err));
      });
    return () => {
      cancelled = true;
    };
  }, [problemId]);

  if (error) {
    return (
      <main className="mx-auto max-w-[1280px] px-4 py-6 sm:px-6">
        <Button variant="outline" size="sm" onClick={onBack} className="mb-4">
          <ArrowLeft className="size-3.5" />
          {t.backToCatalog}
        </Button>
        <div className="bg-card rounded-xl p-6 text-[13.5px] text-muted-foreground">
          Could not load problem <code className="font-mono text-foreground">{problemId}</code> ({error}).
        </div>
      </main>
    );
  }

  if (!detail) {
    return (
      <main className="mx-auto max-w-[1280px] px-4 py-6 sm:px-6">
        <div className="bg-card rounded-xl p-8 text-[13.5px] text-muted-foreground">
          {lang === "ko" ? `${problemId} 도시에 불러오는 중...` : `Loading dossier for ${problemId}...`}
        </div>
      </main>
    );
  }

  const disc = discMap.get(detail.discipline);
  const emb = detail.embedded_artifacts;
  const hasAnyCode =
    Boolean(emb.lean_statement_code) ||
    emb.lean_proof_codes.length > 0 ||
    Boolean(emb.certificate_code) ||
    Boolean(emb.certificate_payload);

  const codeInfo = (() => {
    if (activeTab === "proof" && emb.lean_proof_codes[0]) {
      return {
        code: emb.lean_proof_codes[0].code,
        filename: emb.lean_proof_codes[0].path,
        lang: "lean" as const,
      };
    }
    if (activeTab === "statement" && emb.lean_statement_code) {
      return {
        code: emb.lean_statement_code,
        filename: detail.artifacts.lean_statement || "Statement.lean",
        lang: "lean" as const,
      };
    }
    if (activeTab === "cert_script" && emb.certificate_code) {
      return {
        code: emb.certificate_code,
        filename: detail.artifacts.certificate_script || "verify.py",
        lang: "python" as const,
      };
    }
    if (activeTab === "cert_json" && emb.certificate_payload) {
      return {
        code: JSON.stringify(emb.certificate_payload, null, 2),
        filename: detail.artifacts.certificate_json || "certificate.json",
        lang: "json" as const,
      };
    }
    return { code: "", filename: "", lang: "lean" as const };
  })();

  const handleInspectArtifact = (path: string) => {
    if (path.includes("Proofs/")) setActiveTab("proof");
    else if (path.includes("Statements/")) setActiveTab("statement");
    else if (path.endsWith(".py")) setActiveTab("cert_script");
    else if (path.endsWith(".json")) setActiveTab("cert_json");
    document.getElementById("artifacts-inspector")?.scrollIntoView({ behavior: "smooth" });
  };

  return (
    <main className="mx-auto max-w-[1280px] space-y-4 px-4 py-5 sm:px-6">
      {/* Top Dossier Header Card */}
      <section className="bg-card rounded-xl p-5 sm:p-6">
        <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
          <Button variant="outline" size="sm" onClick={onBack}>
            <ArrowLeft className="size-3.5" />
            <span>{t.backToCatalog}</span>
          </Button>
          <span className="font-mono text-[11.5px] text-muted-foreground">
            {detail.id} · {t.updatedLabel} {detail.updated_at}
          </span>
        </div>

        <div className="flex flex-wrap items-center gap-1.5">
          <button
            type="button"
            onClick={() => onSelectDiscipline(detail.discipline)}
            className="cursor-pointer transition-opacity hover:opacity-85"
          >
            <DisciplinePill
              discipline={disc}
              fallbackId={detail.discipline}
              lang={lang}
            />
          </button>
          <TierPill tier={detail.verification_tier} lang={lang} />
          <StatusPill status={detail.status} lang={lang} />
          {detail.provenance && (
            <ProvenancePill kind={detail.provenance.kind} lang={lang} />
          )}
          <span
            data-slot="badge"
            data-variant="outline"
            className="inline-flex h-5 items-center rounded-md px-1.5 font-mono text-[10.5px] text-muted-foreground"
          >
            {t.difficultyLabel} {detail.difficulty}/100
          </span>
        </div>

        <h1 className="mt-3 text-xl font-semibold leading-snug tracking-tight text-foreground sm:text-2xl">
          {lang === "ko" ? detail.title_ko : detail.title}
        </h1>

        {detail.cross_disciplines && detail.cross_disciplines.length > 0 && (
          <div className="mt-2 flex flex-wrap items-center gap-1.5 text-[12px] text-muted-foreground">
            <span>{t.crossTagPrefix}:</span>
            {detail.cross_disciplines.map((cd) => {
              const obj = discMap.get(cd);
              return (
                <button
                  key={cd}
                  type="button"
                  onClick={() => onSelectDiscipline(cd)}
                  className="cursor-pointer hover:opacity-85"
                >
                  <DisciplinePill discipline={obj} fallbackId={cd} lang={lang} />
                </button>
              );
            })}
          </div>
        )}

        <div className="mt-4 flex flex-wrap items-center gap-2">
          <Button variant="default" size="sm" onClick={() => setShowCite(true)}>
            <Quote className="size-3.5" />
            <span>{t.citeBtn}</span>
          </Button>
          <ButtonLink
            variant="outline"
            size="sm"
            href={detail.source.url}
            target="_blank"
            rel="noreferrer"
          >
            <BookOpen className="size-3.5" />
            <span>{lang === "ko" ? "원 논문 보기" : "Read Primary Paper"}</span>
            <ExternalLink className="size-3" />
          </ButtonLink>
          <ButtonLink
            variant="outline"
            size="sm"
            href={`${site.repoUrl}/compare`}
            target="_blank"
            rel="noreferrer"
          >
            <GitPullRequest className="size-3.5" />
            <span>{t.contributePrBtn}</span>
            <ExternalLink className="size-3" />
          </ButtonLink>
        </div>
      </section>

      {/* Dual Translation Workbench: Biology <-> Formal Math */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-2">
        <section className="bg-card flex flex-col rounded-xl p-5">
          <div className="mb-2 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
            {t.bioContextTitle}
          </div>
          <p className="text-[14px] leading-relaxed text-foreground/92">
            {lang === "ko" ? detail.biological_context_ko : detail.biological_context}
          </p>

          <div className="mt-auto pt-4">
            <div className="glass-panel flex items-start gap-2.5 rounded-lg p-3.5 text-[12.5px]">
              <CheckCircle2
                className="mt-0.5 size-4 shrink-0"
                style={{ color: "var(--tier-l1)" }}
              />
              <div>
                <div className="font-medium text-foreground">
                  {t.nonVacuityTitle} —{" "}
                  {detail.non_vacuity.checked ? t.nonVacuityPass : "Pending"}
                </div>
                <p className="mt-1 leading-relaxed text-muted-foreground">
                  {detail.non_vacuity.witness_summary}
                </p>
              </div>
            </div>
          </div>
        </section>

        <section className="bg-card flex flex-col rounded-xl p-5">
          <div className="mb-2 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
            {t.mathTitle}
          </div>
          <p className="text-[13.5px] leading-relaxed text-foreground/90">
            {detail.mathematical_statement}
          </p>

          {detail.equations && detail.equations.length > 0 && (
            <div className="bio-equation-well mt-3 space-y-1.5 overflow-x-auto rounded-lg px-3.5 py-3 font-mono text-[12.5px] text-foreground">
              {detail.equations.map((eq, idx) => (
                <div key={idx} className="whitespace-pre-wrap">
                  {eq}
                </div>
              ))}
            </div>
          )}

          <div className="mt-auto pt-4">
            <div className="glass-panel rounded-lg p-3.5 text-[13px]">
              <div className="mb-1 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
                {t.openTargetLabel}
              </div>
              <p className="leading-relaxed text-foreground/95">
                {lang === "ko" ? detail.open_question_ko : detail.open_question}
              </p>
            </div>
          </div>
        </section>
      </div>

      {/* Reduction & Verification Pipeline */}
      <section className="bg-card rounded-xl p-5">
        <div className="mb-3 flex items-center justify-between gap-2">
          <h2 className="text-[13px] font-semibold tracking-wide text-foreground uppercase">
            {t.reductionTreeTitle}
          </h2>
          <span className="font-mono text-[11.5px] text-muted-foreground tabular-nums">
            {detail.reduction_tree.length} {lang === "ko" ? "단계 노드" : "nodes"}
          </span>
        </div>
        <ReductionTree
          nodes={detail.reduction_tree}
          lang={lang}
          onInspectArtifact={hasAnyCode ? handleInspectArtifact : undefined}
        />
      </section>

      {/* Machine-Verified Artifact Workbench */}
      {hasAnyCode && (
        <section className="bg-card rounded-xl p-5" id="artifacts-inspector">
          <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
            <h2 className="text-[13px] font-semibold tracking-wide text-foreground uppercase">
              {t.artifactsTitle}
            </h2>
            <div
              data-slot="tabs-list"
              data-variant="default"
              role="tablist"
              className="inline-flex flex-wrap items-center gap-0.5 rounded-md bg-muted p-0.5"
            >
              {emb.lean_proof_codes.length > 0 && (
                <button
                  type="button"
                  role="tab"
                  data-slot="tabs-trigger"
                  data-active={activeTab === "proof" ? "" : "false"}
                  onClick={() => setActiveTab("proof")}
                  className={cn(
                    "h-7 rounded-[5px] border border-transparent px-2.5 text-[12px] font-medium cursor-pointer",
                    activeTab === "proof" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
                  )}
                >
                  {t.tabProof}
                </button>
              )}
              {emb.lean_statement_code && (
                <button
                  type="button"
                  role="tab"
                  data-slot="tabs-trigger"
                  data-active={activeTab === "statement" ? "" : "false"}
                  onClick={() => setActiveTab("statement")}
                  className={cn(
                    "h-7 rounded-[5px] border border-transparent px-2.5 text-[12px] font-medium cursor-pointer",
                    activeTab === "statement" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
                  )}
                >
                  {t.tabStatement}
                </button>
              )}
              {emb.certificate_code && (
                <button
                  type="button"
                  role="tab"
                  data-slot="tabs-trigger"
                  data-active={activeTab === "cert_script" ? "" : "false"}
                  onClick={() => setActiveTab("cert_script")}
                  className={cn(
                    "h-7 rounded-[5px] border border-transparent px-2.5 text-[12px] font-medium cursor-pointer",
                    activeTab === "cert_script" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
                  )}
                >
                  {t.tabCertScript}
                </button>
              )}
              {emb.certificate_payload && (
                <button
                  type="button"
                  role="tab"
                  data-slot="tabs-trigger"
                  data-active={activeTab === "cert_json" ? "" : "false"}
                  onClick={() => setActiveTab("cert_json")}
                  className={cn(
                    "h-7 rounded-[5px] border border-transparent px-2.5 text-[12px] font-medium cursor-pointer",
                    activeTab === "cert_json" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
                  )}
                >
                  {t.tabCertJson}
                </button>
              )}
            </div>
          </div>

          <CodeViewer
            code={codeInfo.code}
            lang={codeInfo.lang}
            filename={codeInfo.filename}
            copyLabel={t.copyBtn}
            copiedLabel={t.copySuccess}
          />
        </section>
      )}

      {/* Primary Literature, Provenance & Audit Roles */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-2">
        <section className="glass-panel rounded-xl p-5">
          <div className="mb-2 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
            {t.sourceTitle}
          </div>
          <p className="text-[13.5px] font-medium text-foreground">
            {detail.source.citation}
          </p>
          <div className="mt-2.5 space-y-1 font-mono text-[12px] text-muted-foreground">
            <div>Target: {detail.source.target_ref}</div>
            <div className="truncate">
              URL:{" "}
              <a
                href={detail.source.url}
                target="_blank"
                rel="noreferrer"
                className="text-link hover:underline"
              >
                {detail.source.url}
              </a>
            </div>
            {detail.provenance?.upstream_url && (
              <div className="truncate">
                Seed ({detail.provenance.upstream_source || "upstream"}):{" "}
                <a
                  href={detail.provenance.upstream_url}
                  target="_blank"
                  rel="noreferrer"
                  className="text-link hover:underline"
                >
                  {detail.provenance.upstream_id || detail.provenance.upstream_url}
                </a>
              </div>
            )}
            {detail.provenance?.note && (
              <div className="font-sans text-[12px] text-muted-foreground">
                {detail.provenance.note}
              </div>
            )}
          </div>
        </section>

        <section className="glass-panel rounded-xl p-5">
          <div className="mb-2 flex items-center gap-1.5 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
            <Users className="size-3.5" />
            <span>{t.contributorsTitle}</span>
          </div>
          <div className="flex flex-wrap gap-2">
            {detail.contributors.map((c, idx) => (
              <span
                key={idx}
                className="glass-chosen inline-flex items-center gap-1.5 rounded-md px-2.5 py-1 text-[12px] text-foreground/90"
              >
                <span className="font-mono font-medium">@{c.handle}</span>
                <span className="text-muted-foreground">·</span>
                <span className="text-muted-foreground">{c.role}</span>
              </span>
            ))}
          </div>
        </section>
      </div>

      {showCite && (
        <CitationModal
          problem={detail}
          site={site}
          lang={lang}
          onClose={() => setShowCite(false)}
        />
      )}
    </main>
  );
}
