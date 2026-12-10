import { CornerDownRight, FileCode2 } from "lucide-react";
import type { Lang, ReductionNode } from "@/types";
import { StatusPill, TierPill } from "./ui/tier-pill";
import { Button } from "./ui/button";
import { cn } from "@/lib/utils";

interface ReductionTreeProps {
  nodes: ReductionNode[];
  lang: Lang;
  compact?: boolean;
  onInspectArtifact?: (artifactPath: string) => void;
}

export function ReductionTree({
  nodes,
  lang,
  compact = false,
  onInspectArtifact,
}: ReductionTreeProps) {
  return (
    <div className="space-y-2">
      {nodes.map((node) => {
        const isChild = node.parent !== null;
        return (
          <div
            key={node.id}
            className={cn(
              "glass-panel rounded-lg p-3",
              isChild && (compact ? "ml-4" : "ml-5 sm:ml-7")
            )}
          >
            <div className="flex flex-wrap items-center justify-between gap-2">
              <div className="flex items-center gap-1.5 font-mono text-[11.5px] text-muted-foreground">
                {isChild && <CornerDownRight className="size-3 shrink-0 text-muted-foreground/75" />}
                <span className="font-medium text-foreground/85">
                  {node.parent ? `${node.parent} → ${node.id}` : node.id}
                </span>
              </div>
              <div className="flex flex-wrap items-center gap-1.5">
                <TierPill tier={node.tier} lang={lang} />
                <StatusPill status={node.status} lang={lang} />
              </div>
            </div>

            <div className={cn("mt-1.5 font-medium text-foreground", compact ? "text-[12.5px]" : "text-[13.5px]")}>
              {lang === "ko" ? node.label_ko : node.label}
            </div>

            {!compact && node.note && (
              <p className="mt-1 text-[12.5px] leading-relaxed text-muted-foreground">
                {node.note}
              </p>
            )}

            {node.artifact && onInspectArtifact && (
              <div className="mt-2">
                <Button
                  variant="outline"
                  size="xs"
                  onClick={() => onInspectArtifact(node.artifact!)}
                  className="font-mono text-[11px]"
                >
                  <FileCode2 className="size-3" />
                  <span className="truncate">{node.artifact}</span>
                </Button>
              </div>
            )}
          </div>
        );
      })}
    </div>
  );
}
