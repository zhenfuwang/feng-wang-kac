import FengWangKac.BoltzmannFifthUnweight

/-! # One-coordinate superquadratic moments and their time measurability -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

def atLabel (γ : ℝ) (i : Fin n) (V : Configuration n) := power γ (V i)

theorem coordinate (hz : Chain b γ f I Z) (hf : TwoGaussians f c C a A)
    (hk : 0 < k) (hk' : 2 + gain γ ≤ gain γ * k)
    (hn : 2 ≤ n) (ht : 0 ≤ t) (i : Fin n) :
    Expected volume (fun V => atLabel γ i V * Z n t V)
      ((n:ℝ)⁻¹ * expect (Z n t) (kept γ) + reserve k f) := by
  have hl := hz.full_law hn ht
  have he := power_expected hz hf hk hk' hn ht
  have hc : Continuous (atLabel γ i) := (power_continuous γ).comp (continuous_apply i)
  have hu : Integrable (fun V => power γ (V i) * Z n t V) := by
    refine he.integrable.mono' (hc.aestronglyMeasurable.mul
      hl.integrable.aestronglyMeasurable) ?_
    filter_upwards [hl.nonneg] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (power_nn _ _) hV)]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => power_nn γ (V j)) (Finset.mem_univ i)) hV
  have hv : Integrable (fun V => Z n t V * power γ (V i)) := by simpa only [mul_comm] using hu
  have hh := (sum_marginal (g := power γ) (hz.symmetric hn ht) hv).2
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hu,le_of_mul_le_mul_left ?_ hp⟩
  simp only [marginalMean,mul_comm (Z n t _)] at hh
  rw [mul_add,mul_inv_cancel_left₀ hp.ne']
  exact hh.symm.trans_le he.le

theorem smooth_power (γ : ℝ) (i : Fin n) : ContDiff ℝ 2 (atLabel γ i) := by
  have hs : ContDiff ℝ 2 bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  have hh : ContDiff ℝ 2 (power γ) := hs.rpow_const_of_ne (fun v => (bracket_pos v).ne')
  exact hh.comp (contDiff_apply ℝ Velocity i)

theorem label_measurable (hz : Chain b γ f I Z) (hf : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (ht : 0 ≤ t) (i : Fin n) :
    AEStronglyMeasurable (fun s => expect (Z n s) (atLabel γ i))
      (volume.restrict (Ioc 0 t)) := by
  let X := fun m s => expect (Z n s) (mask m * atLabel γ i)
  have hm (m : ℕ) : AEStronglyMeasurable (X m) (volume.restrict (Ioc 0 t)) := by
    obtain ⟨_,hl⟩ := test_bound (mask_smooth m (smooth_power γ i)) (mask_compact _ _)
    exact ((expect_continuous hz hn ht hl).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  obtain ⟨k,hk,hk'⟩ := choose_power hz.soft
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hi := (coordinate hz hf hk hk' hn hs.1.le i).integrable
  simpa only [X,expect,Pi.mul_apply,mul_assoc] using weighted_limit hi

end Late
end FengWangKac.Boltzmann
