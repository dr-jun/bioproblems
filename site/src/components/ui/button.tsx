import * as React from "react";
import { cn } from "@/lib/utils";

type ButtonVariant = "default" | "outline" | "secondary" | "ghost" | "destructive";
type ButtonSize = "default" | "sm" | "xs" | "icon" | "icon-xs";

const VARIANT_CLASSES: Record<ButtonVariant, string> = {
  default: "bg-primary text-primary-foreground border border-transparent",
  outline: "border border-border bg-background text-foreground",
  secondary: "border border-transparent bg-secondary text-secondary-foreground",
  ghost: "border border-transparent bg-transparent text-muted-foreground hover:bg-accent hover:text-foreground",
  destructive: "border border-transparent bg-destructive/10 text-destructive",
};

const SIZE_CLASSES: Record<ButtonSize, string> = {
  default: "h-8 px-3 text-[13px] rounded-lg gap-1.5",
  sm: "h-7 px-2.5 text-[12.5px] rounded-lg gap-1.5",
  xs: "h-6 px-2 text-[12px] rounded-md gap-1",
  icon: "size-8 rounded-lg",
  "icon-xs": "size-6 rounded-md",
};

export interface ButtonProps extends React.ButtonHTMLAttributes<HTMLButtonElement> {
  variant?: ButtonVariant;
  size?: ButtonSize;
}

export function Button({
  variant = "default",
  size = "default",
  className,
  type = "button",
  ...props
}: ButtonProps) {
  return (
    <button
      type={type}
      data-slot="button"
      data-variant={variant}
      className={cn(
        "group/button inline-flex shrink-0 items-center justify-center font-medium whitespace-nowrap transition-colors outline-none select-none cursor-pointer disabled:pointer-events-none disabled:opacity-45 focus-visible:ring-[3px] focus-visible:ring-ring/50 [&_svg]:size-3.5 [&_svg]:shrink-0",
        VARIANT_CLASSES[variant],
        SIZE_CLASSES[size],
        className
      )}
      {...props}
    />
  );
}

export interface ButtonLinkProps extends React.AnchorHTMLAttributes<HTMLAnchorElement> {
  variant?: ButtonVariant;
  size?: ButtonSize;
}

export function ButtonLink({
  variant = "outline",
  size = "default",
  className,
  ...props
}: ButtonLinkProps) {
  return (
    <a
      data-slot="button"
      data-variant={variant}
      className={cn(
        "group/button inline-flex shrink-0 items-center justify-center font-medium whitespace-nowrap transition-colors outline-none select-none no-underline focus-visible:ring-[3px] focus-visible:ring-ring/50 [&_svg]:size-3.5 [&_svg]:shrink-0",
        VARIANT_CLASSES[variant],
        SIZE_CLASSES[size],
        className
      )}
      {...props}
    />
  );
}
