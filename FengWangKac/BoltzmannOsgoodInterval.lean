import FengWangKac.BoltzmannOsgoodGrowth

/-! # Local comparison on right intervals with scale-dependent integrable bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

/-- The first time of possible disagreement belongs to the agreement set.
A right neighborhood of agreement at each such time then covers the half-line. -/
theorem propagate_zero (hC : 0 < C) (hz : Z 0 = 0)
    (hp : ∀ t, 0 ≤ t → 0 ≤ Z t)
    (hg : ∀ s t, 0 ≤ s → s ≤ t → Z t-Z s ≤ C*(t-s))
    (hr : ∀ s, 0 ≤ s → Z s = 0 → ∃ t > s, ∀ r ∈ Icc s t, Z r = 0)
    (ht : 0 ≤ t) : Z t = 0 := by
  by_contra h
  let bad := {r : ℝ | 0 ≤ r ∧ Z r ≠ 0}
  have hn : bad.Nonempty := ⟨t,ht,h⟩
  have hl : ∀ r ∈ bad, 0 ≤ r := fun r hr => hr.1
  have hb : BddBelow bad := ⟨0,hl⟩
  let s := sInf bad
  have hs : 0 ≤ s := le_csInf hn hl
  have he : Z s = 0 := by
    rcases hs.eq_or_lt with he|he
    · rwa [← he]
    by_contra ha
    have hq := (hp s hs).lt_of_ne (Ne.symm ha)
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt he
      (sub_lt_self s (div_pos hq hC)))
    obtain ⟨hr₀,hr₁⟩ := max_lt_iff.mp hr
    have h₀ : Z r = 0 := by
      by_contra hh
      exact hr'.not_ge (csInf_le hb (show r ∈ bad from ⟨hr₀.le,hh⟩))
    have hh := (lt_div_iff₀ hC).mp (show s-r < Z s/C by linarith)
    linarith only [hg r s hr₀.le hr'.le,h₀,hh]
  obtain ⟨a,ha,hz'⟩ := hr s hs he
  obtain ⟨r,hr,hra⟩ := exists_lt_of_csInf_lt hn ha
  exact hr.2 (hz' r ⟨csInf_le hb hr,hra.le⟩)

/-- The comparison rate may depend on the scale. Only its integral on
this interval is tested, and only along an unbounded set of indices. -/
def ShortControl (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto (fun n => 2^n * ε n) atTop (𝓝 0) ∧
    ∃ᶠ n : ℕ in atTop, ∃ B E, Control b γ u B E s t ∧
      (∫ r in Ioc s t, B r) ≤ (n:ℝ)/2 ∧ (∫ r in Ioc s t, E r) ≤ ε n

theorem ShortControl.restrict (hc : ShortControl b γ u s t) (hh : Ioc a A ⊆ Ioc s t) :
    ShortControl b γ u a A := by
  obtain ⟨ε,he,h⟩ := hc
  refine ⟨ε,he,h.mono ?_⟩
  rintro n ⟨B,E,hc,hb,he⟩
  exact ⟨B,E,hc.restrict hh,
    (segment_mono hc.rate (hc.row.mono fun _ h => h.1) hh).trans hb,
    (segment_mono hc.remainder (hc.row.mono fun _ h => h.2.1) hh).trans he⟩

theorem Mixture.agree (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hc : ShortControl b γ u s t)
    (hz : mixtureGap A₀ u s = 0) : mixtureGap A₀ u t = 0 := by
  obtain ⟨ε,he,h⟩ := hc
  refine le_antisymm ?_ (A₀.gap_range H (hs.trans ht)).1
  by_contra! hd
  have hl : Tendsto (fun n => 2^n * ε n * (1+I^2)) atTop (𝓝 0) := by
    simpa using he.mul_const (1+I^2)
  obtain ⟨n,⟨B,E,hc,hb,hr⟩,hn⟩ := (h.and_eventually (hl.eventually (gt_mem_nhds hd))).exists
  have hu := A₀.stability H hs ht hc n hb
  rw [hz,zero_add,← mul_assoc] at hu
  exact hn.not_ge (hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
