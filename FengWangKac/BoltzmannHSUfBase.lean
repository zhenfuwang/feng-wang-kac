import FengWangKac.BoltzmannHSUfStart

/-! # Uniform third-difference estimates and the initial Hölder class -/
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

theorem initial_gain (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) :
    Later u T (Gain 3 (2 + regularity ν₀ a A)) := by
  intro τ hτ
  obtain ⟨M,hM,hs⟩ := strip hu hγ hb.folded
  have hg := hu.initial.bounds
  obtain ⟨B,hB⟩ := Third.budget hb hg.lower_pos γ M T C a A L
  obtain ⟨r,hr,hr'⟩ := small_eventually
  let α := regularity ν₀ a A
  have ha : 0 < α := regularity_pos hb.exponent.1 hg.decay hg.exponent
  let P := max (B/τ) (2*M/r^α)
  have hP : 0 < P := lt_of_lt_of_le (div_pos hB.positive hτ) (le_max_left _ _)
  refine ⟨P,hP,?_⟩
  intro t ht h xs hh hw hn v
  have ht₀ := Icc_subset_Icc_left hτ.le ht
  have ht' : 0 < t := hτ.trans_le ht.1
  match xs with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn
  | [x,y,z] =>
    simp only [fits_cons] at hw
    have m : Mesh x y z h := ⟨hh,hw.1,hw.2.1,hw.2.2.1⟩
    have hh₀ := hh.1
    change |cube x y z (u t) v| ≤ P*h^(2+α)
    rw [Real.rpow_add hh₀,Real.rpow_two]
    by_cases he : h ≤ r
    · have hi := positive_bound hB hb hγ hu hs (hr' h ⟨hh₀,he⟩) m ht₀ v
      have hj := positive_bound hB hb hγ hu hs (hr' h ⟨hh₀,he⟩) m.flip ht₀ (v+x)
      rw [cube_neg] at hj
      have hk : B/t ≤ P := (div_le_div_of_nonneg_left hB.positive.le hτ ht.1).trans
        (le_max_left _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
      rw [div_mul_eq_mul_div,le_div_iff₀ ht',
        show |cube x y z (u t) v| * t = |t*cube x y z (u t) v| by
          rw [abs_mul,abs_of_pos ht',mul_comm t],abs_le]
      unfold α
      constructor <;> linarith only [hi,hj]
    have hk : 2*M/h^α ≤ P := (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hr α) (Real.rpow_le_rpow hr.le (le_of_not_ge he) ha.le)).trans
      (le_max_right _ _)
    refine (cube_uniform (hs.data t ht₀).second m v).trans ?_
    have hi := (div_le_iff₀ (Real.rpow_pos_of_pos hh₀ α)).mp hk
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg h)).trans_eq (by ring)

theorem initial (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) : Strong u T 2 (regularity ν₀ a A/2/2) := by
  let α := regularity ν₀ a A
  have hg := hu.initial.bounds
  have ha : 0 < α := regularity_pos hb.exponent.1 hg.decay hg.exponent
  have h₀ : α ≤ 1/4 := min_le_left _ _
  refine ⟨⟨half_pos (half_pos ha),show α/2/2 < 1 by linarith⟩,fun k τ hτ => ?_⟩
  obtain ⟨n,hn⟩ := next_index (half_pos ha) k
  obtain ⟨B,hB,hi⟩ := initial_gain hu hγ hb τ hτ
  have hp := startPrice_pos C a L (n+(k*1+k))
  refine ⟨_,hp.trans_le (nextPrice_ge n k hp.le
    (show 0 ≤ B+4*(1:ℕ)*startPrice C a L (n+(k*1+k)) by positivity)
    (half_pos ha)),fun t ht => ?_⟩
  exact start_transfer (start (hu.slice t (Icc_subset_Icc_left hτ.le ht)) _) (hi t ht)
    ha hB.le hn

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
