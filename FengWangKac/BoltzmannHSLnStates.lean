import FengWangKac.BoltzmannHSLnUniformDefect

/-! # Collision equilibria in a uniformly tight class of time slices -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

/-- A class of time slices with common moments and translation control. -/
structure Controlled (f g : Velocity → ℝ) (K B M : ℝ) : Prop where
  slice : ∃ c C a A L, LogSlice f c C a A L
  same : SameMoments f g
  translate : TranslationBound f K
  cubic : Expected volume (fun v => f v^3) B
  fourth : Expected volume (Relaxation.weight 4 f) M

namespace Controlled

theorem density (h : Controlled f g K B M) : PositiveDensity f := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.slice
  exact hf.density

theorem finite (h : Controlled f g K B M) : Third f := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.slice
  exact third_slice hf

theorem third (h : Controlled f g K B M) : moment 3 f ≤ M := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.slice
  exact (Uniform.moment_le hf (by decide : 0 < 4) (by decide)).trans h.fourth.le

theorem blurred (h : Controlled f g K B M) (ha : 0 < a) :
    Expected volume (Relaxation.weight 3 (blur a f)) (8 * (moment 3 (thermal a 0) * M)) := by
  obtain ⟨hg,hg'⟩ := h.finite.convolution ha
  exact ⟨hg.integrable,hg'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    h.third (moment_nonneg (thermal_density ha 0) _)) (by norm_num))⟩

theorem tight (hs : ∀ n, Controlled (seq n) g K B M) (ha : 0 < a)
    (hl : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))) :
    Relaxation.Tight (fun n => blur a (seq n)) f (thermalScale a)
      (8 * (moment 3 (thermal a 0) * M)) :=
  ⟨fun n => blur_continuous (hs n).density ha,
    fun n v => ((blur_density (hs n).density ha).pos v).le,
    fun n => blur_bound (hs n).density ha,fun n => (hs n).blurred ha,hl⟩

theorem positive (hs : ∀ n, Controlled (seq n) g K B M) (ha : 0 < a)
    (hl : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))) (v : Velocity) :
    0 < f v := by
  have hm := (moment_nonneg (hs 0).density 3).trans (hs 0).third
  have hh : Relaxation.floor a (M+1) v ≤ (M+1)*f v := by
    apply ge_of_tendsto ((hl v).const_mul (M+1))
    filter_upwards with n
    obtain ⟨_,_,_,_,_,hf⟩ := (hs n).slice
    exact blur_lower hf ha (hs n).third v
  exact pos_of_mul_pos_right ((floor_pos ha _ _).trans_le hh) (by positivity)

theorem identify_limit (hs : ∀ n, Controlled (seq n) g K B M)
    (hg : Third g) (he : Equilibrium g) (ha : 0 < a) (hc : Continuous f)
    (hd : Tendsto (fun n => defect (seq n)) atTop (𝓝 0))
    (hl : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))) :
    f = blur a g := by
  have hq := (hg.convolution ha).1
  have ht := tight hs ha hl
  have hcont := blur_continuous hg.density ha
  have hpos := positive hs ha hl
  have hEq := limit_equilibrium (fun n => (hs n).density) ha hd hl
  obtain ⟨c,z,d,hp⟩ := Relaxation.comparison hc hpos hEq hcont
    hq.density.pos (blur_equilibrium hg.density he ha)
  have h := polynomial_test c z d
  refine identify hc hcont hpos hq.density.pos hp.symm
    (test_int h ht.expected.integrable ht.measurable)
    (test_int h hq.integrable hcont.aestronglyMeasurable) ?_
  refine tendsto_nhds_unique (ht.test h) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (blur_same (hs n).finite hg (hs n).same ha c z d).symm)

end Controlled

end Continuation.Viscosity
end FengWangKac.Boltzmann
