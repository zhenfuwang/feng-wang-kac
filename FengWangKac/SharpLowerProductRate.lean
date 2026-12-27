import FengWangKac.SharpLowerEndpoint
import FengWangKac.KacWeakUniqueness

/-! # Continuity of the product source and a uniform bound for the scaled discrepancy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

def referenceSource (u : ℝ → Velocity → ℝ) (K : Velocity × Velocity → ℝ) (t : ℝ) :=
  pairMean (u t) K

theorem Control.profiles (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (t : ℝ) (ht : t ∈ Icc 0 1) : GaussianProfile l L (u t) ∧ Continuous (u t) := by
  obtain ⟨P,hP,h₀,_⟩ := hi.exists_unique_weak_kac (by decide : 0 < 2)
  have hd := h.window.bounds (by decide : 0 < 2) P hP (.of_eq h₀) t ht
  exact ⟨hd.profile,hd.cont⟩

theorem Control.source_continuous (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (hk : SingularTest C K) : ContinuousOn (referenceSource u K) (Icc 0 1) := by
  obtain ⟨W,hw⟩ := majorant h.window.lower h.window.upper
  have hj := (hk.integrable (ae_of_all _ fun V => (hw.positive V).le)
    hw.integrable hw.square).norm
  have hc (v) : ContinuousOn (fun t => u t v) (Icc 0 1) :=
    h.continuity.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun t ht => ⟨ht.1,mem_univ _⟩
  refine continuousOn_of_dominated
    (F := fun t V => tensorDensity (u t) V * two K V) (fun t ht =>
      (tensorDensity_integrable (h.profiles hi t ht).1.integrable).aestronglyMeasurable.mul
        (two_meas hk.1).aestronglyMeasurable) ?_ hj ?_
  · intro t ht
    obtain ⟨hf,hd⟩ := h.profiles hi t ht
    filter_upwards [hw.bound hf hd] with V hv
    simp only [norm_mul,Real.norm_of_nonneg (tensorDensity_pos hf.pos V).le,
      Real.norm_of_nonneg (hw.positive V).le]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · filter_upwards with V
    simp only [tensorDensity,Fin.prod_univ_two]
    exact ((hc _).mul (hc _)).mul continuousOn_const

theorem Control.error_eq (h : Control l L D p M J u) (s : Sample u) (hk : SingularTest C K) :
    s.error K = particleSource s.size s.P K s.t - ((s.n:ℝ)-1) * referenceSource u K s.t := by
  obtain ⟨hi,hj⟩ := (h.bounds s).pair_integrals s.size h.window.lower h.window.upper (h.hardy s) hk
  rw [Sample.error,pairGap,gap_eq hi hj,mul_sub]
  rfl

theorem Control.error_bound (h : Control l L D p M J u) (hk : SingularTest C K) :
    ∃ B ≥ (0:ℝ), ∀ s : Sample u, |s.error K| ≤ B := by
  obtain ⟨W,hw⟩ := majorant h.window.lower h.window.upper
  let A := 4*D * (1 * (C^2*J) + likelihoodCost 1 * (∫ V, W V * two K V ^ 2))
  refine ⟨√A,sqrt_nonneg _,fun s => ?_⟩
  have hs := (h.bounds s).comparison s.size (h.hardy s) hw zero_lt_one hk
  have he := sqrt_le_sqrt hs
  rw [sqrt_sq_eq_abs,abs_mul,abs_of_pos s.cast_pos] at he
  rw [Sample.error,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.cast_one)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (abs_nonneg _)).trans he

end FengWangKac.Sharp.Lower
