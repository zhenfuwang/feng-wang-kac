import FengWangKac.SharpCrossMajor

/-! # The mixed Coulomb term and its radial decomposition -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def mixed (f s : Velocity → ℝ) (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  ⟪φ z.1,coulomb (z.1-z.2) (φ z.2)⟫_ℝ * s z.2 * f z.1

def nearTerm (d : ℝ) (f s : Velocity → ℝ) (φ : Velocity → Velocity)
    (z : Velocity × Velocity) :=
  (1-far d z.1 z.2) * mixed f s φ z

def farTerm (d : ℝ) (f s : Velocity → ℝ) (φ : Velocity → Velocity)
    (z : Velocity × Velocity) :=
  far d z.1 z.2 * mixed f s φ z

theorem split (d : ℝ) (f s : Velocity → ℝ) (φ : Velocity → Velocity) :
    mixed f s φ = nearTerm d f s φ + farTerm d f s φ := by
  funext z
  rw [Pi.add_apply,nearTerm,farTerm]
  ring

theorem measurable_far (d : ℝ) : Measurable (fun z : Velocity × Velocity => far d z.1 z.2) :=
  (away_smooth d).continuous.measurable.comp ((continuous_fst.sub continuous_snd).norm.pow 2).measurable

theorem measurable_mixed (hf : Measurable f) (hs : Measurable s) (hφ : Measurable φ) :
    Measurable (mixed f s φ) := by
  have hz : Measurable (fun z : Velocity × Velocity => z.1-z.2) :=
    (continuous_fst.sub continuous_snd).measurable
  have hw := measurable_coulomb.comp (hz.prodMk (hφ.comp measurable_snd))
  have hi : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  exact ((hi.measurable.comp ((hφ.comp measurable_fst).prodMk hw)).mul
    (hs.comp measurable_snd)).mul (hf.comp measurable_fst)

theorem near_major (hd : 0 < d) (hs : ∀ v, 0 ≤ s v) (hf : ∀ v, 0 ≤ f v)
    (hle : ∀ v, f v ≤ s v) (φ : Velocity → Velocity) (z : Velocity × Velocity) :
    ‖nearTerm d f s φ z‖ ≤ nearMajor d s φ z + nearMajor d s φ z.swap := by
  rcases z with ⟨v,w⟩
  simp only [nearTerm,mixed,nearMajor,cost,Prod.swap_prod_mk]
  rw [← mul_assoc,← mul_assoc,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (hs w),abs_of_nonneg (hf v)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (near_pair hd v w (φ v) (φ w)) (hs w))
    (hle v) (hf v) (mul_nonneg (add_nonneg
      (mul_nonneg (localWeight_nonneg _ _ _) (metricSq_nonneg _ _))
      (mul_nonneg (localWeight_nonneg _ _ _) (metricSq_nonneg _ _))) (hs w))).trans_eq (by ring)

end FengWangKac.Sharp.Cross
