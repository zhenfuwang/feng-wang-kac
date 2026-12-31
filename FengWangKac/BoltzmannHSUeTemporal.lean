import FengWangKac.BoltzmannHSUeContact

/-! # The fixed positive-time Hölder gain in arbitrary order -/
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

def Gain (n : ℕ) (σ B : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ ⦃h xs⦄, h ∈ Ioc (0:ℝ) 1 → Fits xs h → xs.length = n →
    ∀ v, |branch xs f v| ≤ B*h^σ

theorem Barrier.absolute_bound (hB : Barrier b d M ν₀ l γ T c A B)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hu : ∀ r ∈ Icc (0:ℝ) T, Holder 8 α M (d+2) (u r))
    (hg : ∀ r ∈ Icc (0:ℝ) T, TwoGaussians (u r) c C a A) (hs : Strip b γ u T L K R)
    (hh : Small h) (hw : Fits xs h) (hn : xs.length = d+2+2)
    (ht : t ∈ Icc 0 T) (v : Velocity) :
    t*|branch xs (u t) v| ≤ B*h^(order (d+2) α+gain ν₀) := by
  cases xs with
  | nil => simp at hn
  | cons x xs =>
    have hw' : Fits (-x::xs) h := by
      rw [fits_cons,norm_neg]
      exact fits_cons.mp hw
    have hi := hB.positive_bound ha hb hγ hu hg hs hh hw hn ht v
    have hj := hB.positive_bound ha hb hγ hu hg hs hh hw' hn ht (v+x)
    have ht' := ht.1
    rw [Real.rpow_add hh.1.1,← mul_assoc]
    rcases le_total 0 (branch (x::xs) (u t) v) with hp|hp
    · rw [abs_of_nonneg hp]
      exact hi
    rw [abs_of_nonpos hp]
    simpa only [branch,inc,add_neg_cancel_right,neg_sub] using hj

theorem Barrier.temporal (hB : Barrier b d M ν₀ l γ T c A B)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hu : ∀ r ∈ Icc (0:ℝ) T, Holder 8 α M (d+2) (u r))
    (hg : ∀ r ∈ Icc (0:ℝ) T, TwoGaussians (u r) c C a A) (hs : Strip b γ u T L K R)
    (hτ : 0 < τ) :
    ∃ U > 0, ∀ t ∈ Icc τ T, Gain (d+2+2) (order (d+2) α+gain ν₀) U (u t) := by
  obtain ⟨r,hr,hr'⟩ := small_eventually
  have hK := budget_nonneg 8 (d+2) (hu _ (left_mem_Icc.mpr hs.time)).nonneg
  have h₀ := hB.positive
  let J := budget 8 (d+2) M/r^(gain ν₀)
  refine ⟨max (B/τ) J,lt_max_of_lt_left (by positivity),?_⟩
  intro t ht h xs hh hw hn v
  have ht' : t ∈ Icc (0:ℝ) T := ⟨hτ.le.trans ht.1,ht.2⟩
  have hh₀ := hh.1
  rcases le_total h r with hi|hi
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hτ,mul_comm _ τ]
    exact (mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)).trans
      (hB.absolute_bound ha hb hγ hu hg hs (hr' _ ⟨hh.1,hi⟩) hw hn ht' v)
  refine ((hu _ ht').high ha hh hw (by omega) hn.le).bound v |>.trans ?_
  rw [Real.rpow_add hh.1,mul_left_comm]
  have he : budget 8 (d+2) M ≤ max (B/τ) J*h^(gain ν₀) := by
    have hj := Real.rpow_le_rpow hr.le hi (gain_range hb.exponent).1.le
    exact (le_of_eq (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr (gain ν₀)).ne').symm).trans
      (mul_le_mul (le_max_right _ _) hj (by positivity) (le_max_of_le_left (by positivity)))
  rw [mul_comm (budget 8 (d+2) M)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
