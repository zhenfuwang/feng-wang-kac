import FengWangKac.BoltzmannRowCount

/-! # An exponential bound for the largest cluster under the product law -/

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

open Sharp.Rosenthal

theorem sample_center (hn : 0 < n) (ρ : ℝ) (V : Configuration n) :
    ∃ i, peakCount ρ Finset.univ V ≤ ballCount (2*ρ) Finset.univ V (V i) := by
  obtain ⟨v,hv⟩ := peakCount_attained ρ Finset.univ V
  rw [← hv,ballCount_card]
  let I := Finset.univ.filter fun i => speed (v,V i) ≤ ρ
  rcases I.eq_empty_or_nonempty with he|⟨i,hi⟩
  · refine ⟨⟨0,hn⟩,?_⟩
    change (I.card:ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact (ballCount_bounds _ _ _ _).1
  refine ⟨i,?_⟩
  rw [ballCount_card]
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hi' : ‖v - V i‖ ≤ ρ := (Finset.mem_filter.mp hi).2
  have hj' : ‖v - V j‖ ≤ ρ := (Finset.mem_filter.mp hj).2
  change ‖V i - V j‖ ≤ _
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub (V i) v (V j)).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hi') hj')

def peakFactor (a L ρ : ℝ) (n : ℕ) :=
  (n:ℝ)*exp (2+n*(crowdFactor a L*ρ^3))

theorem peak_by_sum (hn : 0 < n) (ρ : ℝ) (V : Configuration n) :
    exp (2 * peakCount ρ Finset.univ V) ≤
      ∑ i, exp (2 * ballCount (2*ρ) Finset.univ V (V i)) := by
  obtain ⟨i,he⟩ := sample_center hn ρ V
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he two_pos.le)).trans ?_
  exact Finset.single_le_sum (f := fun j => exp (2 * ballCount (2*ρ) Finset.univ V (V j)))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)

theorem ShellDensity.peak_exp (h : ShellDensity f a m L) (hr : 0 ≤ ρ) (hn : 0 < n) :
    Expected (law (h.density.law : Measure Velocity) n)
      (fun V => exp (2 * peakCount ρ Finset.univ V)) (peakFactor a L ρ n) := by
  have hi := Expected.sum (μ := law (h.density.law : Measure Velocity) n) (u := fun i (V : Configuration n) =>
      exp (2 * ballCount (2*ρ) Finset.univ V (V i)))
    (b := fun _ => exp (2+n*(crowdFactor a L*ρ^3))) Finset.univ (fun i _ => h.rowCount hr i)
  have hx : Measurable (fun V : Configuration n => exp (2 * peakCount ρ Finset.univ V)) :=
    (measurable_const.mul (peakCount_measurable ρ Finset.univ)).exp
  refine (hi.mono hx (fun _ => (exp_pos _).le) (peak_by_sum hn ρ)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,peakFactor,le_refl]

theorem RegularSlice.peak_exp (h : RegularSlice f a m L) (hr : 0 ≤ ρ) (hn : 0 < n) :
    Expected (law (h.density.law : Measure Velocity) n)
      (fun V => exp (2 * peakCount ρ Finset.univ V)) (peakFactor a L ρ n) :=
  ShellDensity.peak_exp h.shellDensity hr hn

end FengWangKac.Boltzmann
