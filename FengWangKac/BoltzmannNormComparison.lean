import FengWangKac.BoltzmannFamilyMaximum
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! # Comparison with a moving barrier for normed-space evolutions -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : ℕ → E} {C x r t L : ℝ}

variable {ι : Type*} {D T : ℝ}

/-- The barrier may grow without bound and may vanish at some indices. In particular
we can estimate a Fourier error directly, before knowing that its quotient by a
power of the frequency is bounded. -/
theorem norm_comparison {Z : ℝ → ι → E} {P : ℝ → ι → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : ∀ i, ContinuousOn (fun s => Z s i) (Icc 0 T))
    (hp : ∀ i, ContinuousOn (fun s => P s i) (Icc 0 T))
    (h0 : ∀ i, ‖Z 0 i‖ ≤ P 0 i)
    (hu : ∀ s ∈ Icc (0:ℝ) T, ∀ i, ‖Z s i‖ ≤ D ∧ 0 ≤ P s i)
    (hd : ∀ s ∈ Ioo (0:ℝ) T, ∀ M, (∀ j, ‖Z s j‖ ≤ P s j + M) → ∀ i,
      ∃ (V : E) (d : ℝ), HasDerivAt (fun t => Z t i) (V - L • Z s i) s ∧
        HasDerivAt (fun t => P t i) d s ∧ ‖V‖ ≤ d + L*P s i + 2*L*M) (i : ι) :
    ‖Z T i‖ ≤ P T i := by
  let U := {φ : E →L[ℝ] ℝ // ‖φ‖ ≤ 1}
  let Y := fun s (j : ι × U) => (j.2.val (Z s j.1) - P s j.1)*exp (-L*s)
  have hl (φ : U) (v : E) : φ.val v ≤ ‖v‖ := by
    calc
      _ ≤ ‖φ.val v‖ := Real.le_norm_self _
      _ ≤ ‖φ.val‖ * ‖v‖ := φ.val.le_opNorm v
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) φ.property
  obtain ⟨φ,hφ,he⟩ := exists_dual_vector'' ℝ (Z T i)
  suffices Y T (i,⟨φ,hφ⟩) ≤ 0 by
    change (φ (Z T i) - P T i)*exp (-L*T) ≤ 0 at this
    rw [he] at this
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left this (exp_pos _))
  refine family_maximum (L := 2*L) (Y := Y) (D := D) (by positivity) hT ?_ ?_ ?_ ?_ _
  · intro j
    exact ((j.2.val.continuous.comp_continuousOn (hc j.1)).sub (hp j.1)).mul
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  · intro j
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((hl j.2 _).trans (h0 j.1))) (exp_pos _).le
  · intro s hs j
    obtain ⟨hz,hp'⟩ := hu s hs j.1
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ hp').trans (hl j.2 _))
      (exp_pos _).le).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) hs.1))).trans hz)
  · intro s hs M hm j
    have hh (k : ι) : ‖Z s k‖ ≤ P s k + M / exp (-L*s) := by
      obtain ⟨ψ,hψ,he'⟩ := exists_dual_vector'' ℝ (Z s k)
      have hh' := hm (k,⟨ψ,hψ⟩)
      change (ψ (Z s k)-P s k)*exp (-L*s) ≤ M at hh'
      rw [he'] at hh'
      rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (exp_pos _)]
      exact hh'
    obtain ⟨V,d,h₁,h₂,h₃⟩ := hd s hs _ hh j.1
    have h₄ : HasDerivAt (fun t => exp (-L*t)) (exp (-L*s)*(-L)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-L)).exp
    refine ⟨_,((j.2.val.hasFDerivAt.comp_hasDerivAt s h₁).sub h₂).mul h₄,?_⟩
    have h₅ := mul_le_mul_of_nonneg_right ((hl j.2 V).trans h₃) (exp_pos (-L*s)).le
    rw [add_mul,mul_assoc (2*L),div_mul_cancel₀ _ (exp_pos _).ne'] at h₅
    simp only [Y,Pi.sub_apply,Function.comp_apply,map_sub,map_smul,smul_eq_mul]
    linarith only [h₅]

end FengWangKac.Boltzmann
