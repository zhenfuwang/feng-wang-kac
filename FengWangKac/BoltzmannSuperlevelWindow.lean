import FengWangKac.BoltzmannSuperlevelComparison

/-! # The time required to double a density threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def speedFactor (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  (constant b γ (Fisher.information f)+1) * 2^(-2-γ) * 2

theorem cost_nn (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :
    0 ≤ constant b γ (Fisher.information f) :=
  constant_nn b γ (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

theorem speed_pos (b : Angular) (γ : ℝ) (f : Velocity → ℝ) : 0 < speedFactor b γ f := by
  have hh := cost_nn b γ f
  unfold speedFactor
  positivity

theorem tail_mono (hf : Density f) (hL : 0 < L) (hM : L ≤ M) :
    tail M f ≤ tail L f :=
  integral_mono (excess_int hf (hL.le.trans hM)) (excess_int hf hL.le)
    (fun _ => max_le_max (sub_le_sub_left hM _) le_rfl)

theorem window (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hw : speedFactor b γ f * M^(-2-γ) * (T-s) ≤ 1) :
    tail (2*M) (u T) ≤ 2 * tail M (u s) := by
  let A := -2-γ
  let P := speedFactor b γ f * M^A
  let Z := fun y : ℝ => M + (P*M)*(y-s)
  have hP : 0 < P := mul_pos (speed_pos _ _ _) (Real.rpow_pos_of_pos hM _)
  have ha : 0 < A := by unfold A; linarith [S.below]
  have hz (y) (hy : y ∈ Icc s T) : M ≤ Z y :=
    le_add_of_nonneg_right (mul_nonneg (mul_pos hP hM).le (sub_nonneg.mpr hy.1))
  have hu (y) (hy : y ∈ Icc s T) : Z y ≤ 2*M := by
    have hh : P * (y-s) ≤ 1 := (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hy.2 _) hP.le).trans hw
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right hh hM.le]
  have hh := comparison hl hs ht hM (by unfold Z; fun_prop : ContinuousOn Z (Icc s T)) hz (by
    intro y hy
    have hy' := Ioc_subset_Icc_self hy
    have he : HasDerivAt Z (P*M) y := by
      simpa only [mul_one] using (((hasDerivAt_id' y).sub_const s).const_mul (P*M)).const_add M
    refine ⟨P*M,he,?_⟩
    have h₁ := hM.trans_le (hz y hy')
    have h₂ := cost_nn b γ f
    have h₃ := Real.rpow_pos_of_pos h₁ A
    have h₄ := Real.rpow_le_rpow h₁.le (hu y hy') ha.le
    calc
      _ < (constant b γ (Fisher.information f)+1)*Z y^A*Z y :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) h₃) h₁
      _ ≤ (constant b γ (Fisher.information f)+1)*(2*M)^A*(2*M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by positivity)) (hu y hy') h₁.le (by positivity)
      _ = P*M := by
        unfold P speedFactor A
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le]
        ring)
  have h₀ := hM.trans_le (hz T (right_mem_Icc.mpr ht))
  rw [show Z s = M by simp [Z],div_le_div_iff₀ h₀ hM] at hh
  refine (tail_mono (hl.density _ (hs.trans ht)) h₀ (hu T (right_mem_Icc.mpr ht))).trans ?_
  apply le_of_mul_le_mul_right _ hM
  exact hh.trans ((mul_le_mul_of_nonneg_left (hu T (right_mem_Icc.mpr ht))
    (tail_nn _ _)).trans_eq (by ring))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
