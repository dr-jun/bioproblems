import {
  Activity,
  Brain,
  CheckCircle2,
  CircleDot,
  Dna,
  FlaskConical,
  GitBranch,
  HeartPulse,
  Microscope,
  Pill,
  Shield,
  Sparkles,
  Sprout,
  Stethoscope,
  TrendingUp,
  XCircle,
} from "lucide-react";
import type {
  Discipline,
  Lang,
  ProblemStatus,
  ProvenanceKind,
  VerificationTier,
} from "@/types";
import { provenanceLabel, statusLabel, tierDescription, tierLabel } from "@/i18n";
import { cn } from "@/lib/utils";

export function DisciplineIcon({ id, className }: { id: string; className?: string }) {
  const cls = cn("size-3.5 shrink-0", className);
  switch (id) {
    case "oncology":
      return <Microscope className={cls} />;
    case "stem-cells":
      return <Sprout className={cls} />;
    case "pharmacology":
      return <Pill className={cls} />;
    case "neuroscience":
      return <Brain className={cls} />;
    case "biochemistry":
      return <FlaskConical className={cls} />;
    case "genomics":
      return <Dna className={cls} />;
    case "development":
      return <Sparkles className={cls} />;
    case "immunology":
      return <Shield className={cls} />;
    case "physiology":
      return <HeartPulse className={cls} />;
    case "clinical":
      return <Stethoscope className={cls} />;
    case "epidemiology":
      return <Activity className={cls} />;
    case "evolution":
      return <TrendingUp className={cls} />;
    default:
      return <CircleDot className={cls} />;
  }
}

export function TierPill({
  tier,
  lang,
  className,
}: {
  tier: VerificationTier;
  lang: Lang;
  className?: string;
}) {
  const styles: Record<VerificationTier, { color: string; bg: string }> = {
    "L1-lean": { color: "var(--tier-l1)", bg: "var(--tier-l1-bg)" },
    "L2-certified": { color: "var(--tier-l2)", bg: "var(--tier-l2-bg)" },
    "L3-reduction": { color: "var(--tier-l3)", bg: "var(--tier-l3-bg)" },
    open: { color: "var(--tier-open)", bg: "var(--tier-open-bg)" },
  };
  const s = styles[tier];
  return (
    <span
      data-slot="badge"
      data-variant="secondary"
      title={tierDescription(tier, lang)}
      style={{ color: s.color, backgroundColor: s.bg }}
      className={cn(
        "inline-flex h-5 items-center gap-1 rounded-md px-1.5 text-[11px] font-medium whitespace-nowrap",
        className
      )}
    >
      <span
        aria-hidden="true"
        className="size-1.5 rounded-full"
        style={{ backgroundColor: s.color }}
      />
      {tierLabel(tier, lang)}
    </span>
  );
}

export function StatusPill({
  status,
  lang,
  className,
}: {
  status: ProblemStatus;
  lang: Lang;
  className?: string;
}) {
  const icon =
    status === "verified" ? (
      <CheckCircle2 className="size-3" style={{ color: "var(--tier-l1)" }} />
    ) : status === "disproved" ? (
      <XCircle className="size-3 text-destructive" />
    ) : status === "partial" ? (
      <GitBranch className="size-3" style={{ color: "var(--tier-l3)" }} />
    ) : (
      <CircleDot className="size-3 text-muted-foreground" />
    );

  return (
    <span
      data-slot="badge"
      data-variant="outline"
      className={cn(
        "inline-flex h-5 items-center gap-1 rounded-md px-1.5 text-[11px] font-medium text-foreground/85 whitespace-nowrap",
        className
      )}
    >
      {icon}
      {statusLabel(status, lang)}
    </span>
  );
}

export function ProvenancePill({
  kind,
  lang,
  className,
}: {
  kind: ProvenanceKind;
  lang: Lang;
  className?: string;
}) {
  return (
    <span
      data-slot="badge"
      data-variant="outline"
      className={cn(
        "inline-flex h-5 items-center rounded-md px-1.5 text-[10.5px] font-medium text-muted-foreground whitespace-nowrap",
        className
      )}
    >
      {provenanceLabel(kind, lang)}
    </span>
  );
}

export function DisciplinePill({
  discipline,
  fallbackId,
  lang,
  className,
}: {
  discipline?: Discipline;
  fallbackId: string;
  lang: Lang;
  className?: string;
}) {
  return (
    <span
      data-slot="badge"
      data-variant="secondary"
      className={cn(
        "inline-flex h-5 items-center gap-1.5 rounded-md bg-secondary px-1.5 text-[11px] font-medium text-foreground/90 whitespace-nowrap",
        className
      )}
    >
      <span
        aria-hidden="true"
        className="size-1.5 rounded-full"
        style={{ backgroundColor: discipline?.accent || "var(--muted-foreground)" }}
      />
      {discipline ? (lang === "ko" ? discipline.ko : discipline.en) : fallbackId}
    </span>
  );
}
