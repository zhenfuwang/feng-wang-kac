import FengWangKac.BoltzmannHSUcBarrier

/-! # Excluding a positive maximum of the normalized difference -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay Regularized

def level (a R η₀ : ℝ) := exp (-(a/2)*R^2) + η₀
def exponent (K R : ℝ) := 2*K * R^2

theorem Strip.cost_pos (hu : Strip b γ u T M C a) (hb : FirstMoment b) :
    0 < cost b γ M C a := by
  have hi := hu.data 0 (left_mem_Icc.mpr hu.time)
  exact ClassicalUpgrade.cost_pos hb hi.ctrl.pos.le hi.nonneg hi.decay γ

theorem Strip.exclude (hu : Strip b γ u T M C a) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hK : cost b γ M C a ≤ K) (hR : 1 ≤ R) (he : Steps ξ η p q p' q' δ)
    (hB : level a R (modulus b δ) ≤ B) (ht : t ∈ Ioc 0 T)
    (hh : 0 ≤ gap ξ η p q p' q' (u t) v)
    (hn : lesser (fun r => gap ξ η p q p' q' (u r)) (exponent K R) B t v < 0)
    (hm : ∀ r ∈ Icc 0 T, ∀ w,
      lesser (fun r => gap ξ η p q p' q' (u r)) (exponent K R) B t v ≤
      lesser (fun r => gap ξ η p q p' q' (u r)) (exponent K R) B r w) : False := by
  have ht' := Ioc_subset_Icc_self ht
  have hk := (hu.cost_pos hb).trans_le hK
  have hr := zero_lt_one.trans_le hR
  have hm' := lesser_max hm ht'
  have hx := hB.trans_lt (lesser_above ht' (show 0 ≤ exponent K R by unfold exponent; positivity) hn)
  simp only [abs_of_nonneg hh] at hm' hx
  have hq := (hu.data t ht').collision hγ hR hb he hm'
    (fun w => (le_abs_self _).trans (hm' w))
  have hd := lesser_derivative ht hh hm (hu.gap_derivative ht' ξ η p q p' q' v)
  have hs := hx.trans_le (le_mul_of_one_le_left hh (one_le_pow₀ (n := 2) hR))
  have h₁ := hb.modulus_nonneg he.pos.le
  unfold estimate at hq
  unfold exponent at hd
  unfold level at hs
  have hy := hq.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  linarith only [hy,hd,mul_lt_mul_of_pos_left hs hk]

theorem Strip.compare (hu : Strip b γ u T M C a) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hK : cost b γ M C a ≤ K) (hR : 1 ≤ R) (he : Steps ξ η p q p' q' δ)
    (hB : level a R (modulus b δ) ≤ B) (hi : ∀ v, |gap ξ η p q p' q' (u 0) v| ≤ B)
    (ht : t ∈ Icc 0 T) (v : Velocity) :
    |gap ξ η p q p' q' (u t) v| ≤ exp (exponent K R*t) * B := by
  let Y := fun r => gap ξ η p q p' q' (u r)
  let g := lesser Y (exponent K R) B
  have hk := (hu.cost_pos hb).trans_le hK
  have hr := zero_lt_one.trans_le hR
  have hM := (hu.data 0 (left_mem_Icc.mpr hu.time)).ctrl.pos
  have h₁ := hb.modulus_nonneg he.pos.le
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hi 0)
  have ha := lesser_joint (hu.gap_joint ξ η p q p' q') (exponent K R) B
  have hi' (w) : 0 ≤ g 0 w := by
    simpa [g,lesser,Y] using sub_nonneg.mpr (hi w)
  have hf : FarNonnegative g T :=
    lesser_far (by unfold exponent; positivity) h₀ (show 0 ≤ 2*M by positivity)
      (fun r hr => (hu.data r hr).gap_tail he)
  by_contra! hv
  have hneg : g t v < 0 := by
    unfold g lesser Y
    rw [exp_neg,sub_neg,lt_inv_mul_iff₀ (exp_pos _)]
    exact hv
  obtain ⟨r,hr,w,hw,hm⟩ := negative_minimum ha hi' hf ht hneg
  rcases le_total 0 (Y r w) with hp|hp
  · exact hu.exclude hb hγ hK hR he hB hr hp hw hm
  have heq : g = lesser (fun z => gap ξ η p' q' p q (u z)) (exponent K R) B := by
    funext z y
    simp only [g,lesser,Y,gap_swap ξ η p q p' q',abs_neg]
  change ∀ r' ∈ Icc 0 T, ∀ w', g r w ≤ g r' w' at hm
  change g r w < 0 at hw
  rw [heq] at hw hm
  exact hu.exclude hb hγ hK hR he.swap hB hr
    (by rw [gap_swap ξ η p q p' q']; exact neg_nonneg.mpr hp) hw hm

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
