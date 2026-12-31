import FengWangKac.BoltzmannHSUmBound
import FengWangKac.BoltzmannHSUkPerturbation

/-! # Every globally regular trajectory has a uniform ceiling in the intermediate range -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
theorem regular_bounded (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Regular b γ u) : Late.Bounded u := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  obtain ⟨_,he,_⟩ := Fisher.regular_uniform hu hf hb H.soft hg hd
  obtain ⟨_,Z,_,_,hg'⟩ := thermal_stationary (heat_pos hf) (bulk (u 0))
  obtain ⟨M,hM,r,hr,δ,hδ,hm⟩ := late_ceiling H hb b.second_pos (u 0) Z
  obtain ⟨τ,hτ⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.2.eventually (gt_mem_nhds hδ)))
  have h₀ := (hτ τ le_rfl).1
  obtain ⟨_,K,_,_,_,hs⟩ := hu (τ+r) (by positivity)
  refine ⟨max K M,lt_max_of_lt_right hM,fun T hT v => ?_⟩
  rcases le_total T (τ+r) with hl|hl
  · exact ((hs.slice T ⟨hT,hl⟩).bounds.upper_const v).trans (le_max_left _ _)
  obtain ⟨_,_,_,_,_,ht⟩ := hu T hT
  refine (hm (Dominates.refl hb) H.soft le_rfl hg hd ht rfl h₀ hl ?_ v).trans (le_max_right _ _)
  exact fun t ht' => ⟨_,hg'.density.integrable,fun y => (hg'.density.pos y).le,
    hg'.bounds.upper_const,le_of_lt (hτ t ht'.1).2⟩

theorem regular_stable (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Regular b γ u) (hf : Datum (u 0) C a L) :
    Late.Robust b γ (u 0) C a L u hf hb.folded := by
  obtain ⟨_,he,_⟩ := Fisher.regular_uniform hu hf.slice hb H.soft hg hd
  exact Late.robust hu rfl (regular_bounded H hb hg hd hu) he hf hb H.soft

theorem scheme_tail (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Viscosity.Scheme b γ f)
    (he : ∀ δ > (0:ℝ), ∃ τ ≥ (0:ℝ), ∀ n : ℕ, ∀ t ≥ τ,
      velocityL1 (S.path n t) (equilibriumDensity f) ≤ δ) :
    ∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ n : ℕ, ∀ t ≥ T, ∀ v, S.path n t v ≤ M := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice 0 le_rfl
  rw [S.initial] at hf
  obtain ⟨_,Z,_,_,hg'⟩ := thermal_stationary (heat_pos hf) (bulk f)
  obtain ⟨M,hM,r,hr,δ,hδ,hm⟩ := late_ceiling H hb
    (add_pos b.second_pos S.extra.second_pos) f Z
  obtain ⟨τ,hτ,hs⟩ := he δ hδ
  refine ⟨M,hM,τ+r,by positivity,fun n t ht v => ?_⟩
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ((by positivity : 0 ≤ τ+r).trans ht)
  refine hm (Dominates.of_scheme S n) (S.kinetic n) (Viscosity.exponent_range S.below n).1.le
    (S.gap n) (Viscosity.Scheme.square γ n) hu (S.initial n) hτ ht ?_ v
  exact fun t ht' => ⟨_,hg'.density.integrable,fun y => (hg'.density.pos y).le,
    hg'.bounds.upper_const,hs n t ht'.1⟩

end FengWangKac.Boltzmann.Continuation.Partial
