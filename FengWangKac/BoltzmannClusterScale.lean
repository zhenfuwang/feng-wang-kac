import FengWangKac.BoltzmannPeakMoment

/-! # A uniform threshold for rare clusters at intermediate scales -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

/-- Parameterize the radius by r⁴. The threshold is r¹⁰, and the lower radius
condition is N r¹⁶ ≥ 1. -/
structure ClusterScale (A r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  mass : 2*A*r^2 ≤ 1
  size : 192*exp 2*r^2 ≤ 1

def clusterRoot (A : ℝ) := (1+192*exp 2+2*A)⁻¹

theorem clusterRoot_scale (hA : 0 ≤ A) : ClusterScale A (clusterRoot A) := by
  have hp : 0 < 1+192*exp 2+2*A := by positivity
  have hs : 1 ≤ 1+192*exp 2+2*A := by linarith only [exp_pos 2,hA]
  have hu : clusterRoot A ≤ 1 := inv_le_one_of_one_le₀ hs
  have hr : 0 < clusterRoot A := inv_pos.mpr hp
  have hh (B : ℝ) (hb : 0 ≤ B) (he : B ≤ 1+192*exp 2+2*A) : B * clusterRoot A ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (show clusterRoot A ^ 2 ≤ clusterRoot A by rw [sq]; exact mul_le_of_le_one_right hr.le hu) hb).trans ?_
    rw [clusterRoot,← div_eq_mul_inv,div_le_one hp]
    exact he
  exact ⟨hr,hu,hh _ (by positivity) (by linarith only [exp_pos 2]),
    hh _ (by positivity) (by linarith only [hA])⟩

theorem ClusterScale.mono (h : ClusterScale A r) (hA : 0 ≤ A) (hs : 0 < s) (he : s ≤ r) :
    ClusterScale A s :=
  ⟨hs,he.trans h.small,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he 2)
    (by positivity : 0 ≤ 2*A)).trans h.mass,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he 2)
      (by positivity : 0 ≤ 192*exp 2)).trans h.size⟩

theorem ClusterScale.prefactor (h : ClusterScale A r) (hN : 0 ≤ M) (hn : 1 ≤ M*r^16) :
    4*M*exp 2 ≤ exp (M*r^10/2) := by
  have hr := h.pos
  have ht := Real.pow_div_factorial_le_exp (M*r^10/2) (by positivity) 3
  norm_num [Nat.factorial] at ht
  have hu : 192*exp 2*r^2 ≤ (M*r^16)^2 :=
    h.size.trans (one_le_pow₀ hn)
  have he : 192*exp 2 ≤ M^2*r^30 := le_of_mul_le_mul_right
    (show 192*exp 2*r^2 ≤ M^2*r^30*r^2 from hu.trans_eq (by ring)) (sq_pos_of_pos hr)
  refine le_trans ?_ ht
  linarith only [mul_le_mul_of_nonneg_left he hN]

theorem ClusterScale.discount (h : ClusterScale (crowdFactor a L) r)
    (hn : 1 ≤ (n:ℝ)*r^16) :
    exp (-((n:ℝ)*r^10)) * peakFactor a L (r^4) n ≤ 1/4 := by
  have hr := h.pos
  have he := h.prefactor (Nat.cast_nonneg n) hn
  have hd : (n:ℝ)*(crowdFactor a L*(r^4)^3) ≤ n*r^10/2 := by
    linarith only [mul_le_mul_of_nonneg_right h.mass (by positivity : 0 ≤ (n:ℝ)*r^10)]
  rw [peakFactor,le_div_iff₀ (by norm_num : (0:ℝ) < 4),exp_add]
  calc
    _ = (4*n*exp 2) * exp (-((n:ℝ)*r^10) + n*(crowdFactor a L*(r^4)^3)) := by
      rw [exp_add]; ring
    _ ≤ exp (n*r^10/2) * exp (-((n:ℝ)*r^10) + n*(crowdFactor a L*(r^4)^3)) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; linarith only [hd]

end FengWangKac.Boltzmann
