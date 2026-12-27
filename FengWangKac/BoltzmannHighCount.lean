import FengWangKac.BoltzmannBandBounds
import FengWangKac.BoltzmannSparseStatistic

/-! # Exponential moment of the empirical high-energy fraction -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}

def highFraction (m : ℝ) (V : Configuration n) := sampleMean (highMark m) V

@[fun_prop] theorem measurable_highFraction (m : ℝ) :
    Measurable (highFraction (n := n) m) := measurable_sampleMean (measurable_highMark _)

theorem highFraction_nonneg (m : ℝ) (V : Configuration n) : 0 ≤ highFraction m V :=
  mul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)
    (Finset.sum_nonneg fun _ _ => highMark_nonneg _ _)

theorem count_eq (hn : 0 < n) (m : ℝ) (V : Configuration n) :
    (n:ℝ) * highFraction m V = ∑ i, highMark m (V i) :=
  mul_inv_cancel_left₀ (by exact_mod_cast hn.ne') _

theorem highFraction_le (hn : 0 < n) (m : ℝ) (V : Configuration n) : highFraction m V ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [count_eq hn,mul_one]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (highMark_range m (V i)).2)

theorem BandBounds.one_mark_exp (h : BandBounds W f m δ s B) :
    Expected (h.density.law : Measure Velocity) (fun v => exp (2*(δ*m)*highMark m v))
      (exp (B * bandTail δ m ^ 14)) := by
  have hh := (Expected.const _ 1).add (h.tail.scale (exp_pos (2*(δ*m))).le)
  have he : exp (2*(δ*m)) * bandTail δ m ^ 16 = bandTail δ m ^ 14 := by
    rw [bandTail,← exp_nat_mul,← exp_nat_mul,← exp_add]
    push_cast
    congr 1
    ring
  refine (hh.trans ?_).mono (by fun_prop) (fun _ => (exp_pos _).le) ?_
  · rw [mul_left_comm,he,add_comm]
    exact add_one_le_exp _
  intro v
  unfold highMark
  split
  · rw [mul_one,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  simp

theorem BandBounds.fraction_exp (h : BandBounds W f m δ s B) (hn : 0 < n) :
    Expected (law (h.density.law : Measure Velocity) n)
      (fun V => exp (2*(δ*m)*(n*highFraction m V))) (exp (n*(B*bandTail δ m^14))) := by
  have hp := h.decay
  have hm : 0 < m := one_pos.trans_le h.level
  constructor
  · refine (integrable_const (exp (2*(δ*m)*(n:ℝ)))).mono'
      (by fun_prop) (ae_of_all _ fun V => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    gcongr
    simpa using mul_le_mul_of_nonneg_left (highFraction_le hn m V)
      (by positivity : 0 ≤ (n:ℝ))
  have he := pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h.one_mark_exp.le n
  simp only [count_eq hn,Finset.mul_sum,exp_sum,exp_nat_mul]
  refine le_trans (le_of_eq ?_) he
  exact (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (h.density.law : Measure Velocity))
    (fun v => exp (2*(δ*m)*highMark m v))).trans (by rw [Fintype.card_fin])

end FengWangKac.Boltzmann
