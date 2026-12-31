import FengWangKac.BoltzmannHSUeAxis

/-! # Sampling finitely many directions at large velocities -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

open Regularized.Transport

def grid (v : Velocity) := Finset.range (⌊2*π*radius v⌋₊+1)

def sampleAngle (v : Velocity) (n : ℕ) := n / radius v - π

theorem grid_bound (v : Velocity) : ((grid v).card : ℝ) ≤ (2*π+1)*radius v := by
  have hR := radius_pos v
  rw [grid,Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (by positivity : 0 ≤ 2*π*radius v),radius_two v]

theorem close_sample (v : Velocity) (ht : t ∈ Icc (-π) π) :
    ∃ n ∈ grid v, |t-sampleAngle v n| ≤ 1/radius v := by
  have hr := radius_pos v
  let a := (t+π)*radius v
  have hp : 0 ≤ a := mul_nonneg (by linarith [ht.1]) hr.le
  refine ⟨⌊a⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)),?_⟩
  · unfold a
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hr.le
  have hi := Nat.floor_le hp
  have hj := Nat.lt_floor_add_one a
  unfold a at hi hj
  rw [sampleAngle,abs_le]
  constructor <;> field_simp <;> linarith

theorem near_radius (hz : point v z) (hs : 0 < X.1)
    (hw : ‖spinTangent X - z‖ ≤ 1) :
    ‖v‖ + 1 ≤ X.1 ∧ X.1 ≤ ‖v‖ + 3 := by
  have hi := (abs_norm_sub_norm_le _ _).trans hw
  rw [spinTangent,spoke_norm,hz.1,abs_of_pos hs,radius,abs_le] at hi
  constructor <;> linarith

theorem transverse (hz : point v z) (hs : 0 < X.1)
    (hw : ‖spinTangent X - z‖ ≤ 1) : |⟪v,side X.2⟫_ℝ| ≤ 1 := by
  have hi := (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [inner_sub_right,hz.2,sub_zero,tangent_side,real_inner_smul_right,abs_mul,
    abs_of_pos hs,mul_one] at hi
  exact (mul_le_mul_iff_right₀ hs).mp (hi.trans (by linarith [(near_radius hz hs hw).1]))

theorem good_sample (hz : point v z) (hs : 0 < X.1)
    (hw : ‖spinTangent X - z‖ ≤ 1) :
    ∃ n ∈ grid v, ‖v-X.1 • axisAt false X.2 (sampleAngle v n)‖ ≤ 7 := by
  obtain ⟨h₁,h₂⟩ := near_radius hz hs hw
  have hr : |X.1-‖v‖| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,he⟩ := near_axis X.2 v hr (transverse hz hs hw)
  obtain ⟨n,hn,hi⟩ := close_sample v ht
  have hR := radius_pos v
  refine ⟨n,hn,(norm_sub_le_norm_sub_add_norm_sub _ (X.1 • axisAt false X.2 t) _).trans ?_⟩
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hs.le]
  refine (add_le_add he (mul_le_mul_of_nonneg_left
    ((axis_lip _ _ _).trans hi) hs.le)).trans ?_
  rw [← mul_div_assoc,mul_one]
  have hu : X.1 / radius v ≤ 2 := by
    rw [div_le_iff₀ hR,radius]
    linarith [norm_nonneg v]
  linarith

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
