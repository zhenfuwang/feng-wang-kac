import FengWangKac.BoltzmannTinyProduction

/-! # A geometric budget for the dyadic shell sum -/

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

def shellRatio : ℝ := √(√((1:ℝ)/2))

theorem shellRatio_pos : 0 < shellRatio := by unfold shellRatio; positivity

theorem shellRatio_pow : shellRatio^4 = 1/2 := by
  rw [shellRatio,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (by norm_num)]

theorem shellRatio_lt : shellRatio < 1 := by
  by_contra! he
  have hh := one_le_pow₀ (n := 4) he
  rw [shellRatio_pow] at hh
  norm_num at hh

theorem shell_half (r : ℝ) : (r*shellRatio)^4 = r^4/2 := by
  rw [mul_pow,shellRatio_pow]
  ring

theorem dyadic_depth (n : ℕ) (r : ℝ) : ∃ d : ℕ, (n:ℝ)*(r*shellRatio^d)^16 ≤ 1 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one shellRatio_pos.le shellRatio_lt
  have he := (((ht.const_mul r).pow 16).const_mul (n:ℝ))
  simp only [mul_zero,zero_pow (by decide : (16:ℕ) ≠ 0)] at he
  exact (he.eventually (Iic_mem_nhds zero_lt_one)).exists

def innerCost (a m L B r : ℝ) :=
  tinyCost a m L B + shellCost a m L B / (1 - shellRatio) * r

theorem innerCost_pos (ha : 0 < a) (hL : 0 < L) (m : ℝ) (hB : 0 < B) (hr : 0 < r) :
    0 < innerCost a m L B r :=
  add_pos (tinyCost_pos ha hL m hB)
    (mul_pos (div_pos (shellCost_pos ha hL m hB) (sub_pos.mpr shellRatio_lt)) hr)

theorem innerCost_step (a m L B r : ℝ) :
    innerCost a m L B (r*shellRatio) + shellCost a m L B*r = innerCost a m L B r := by
  unfold innerCost
  have hh := sub_pos.mpr shellRatio_lt
  field_simp
  ring

theorem SoftPart.inner_base_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : (n:ℝ)*r^16 ≤ 1) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ innerCost a m L b.betaTwo r * entropyScale F f := by
  have hp := hr.pos
  have hn' : 0 < (n:ℝ) := by positivity
  have hs' : (r^4)^4 ≤ (n:ℝ)⁻¹ := by
    rw [← one_div,le_div_iff₀ hn',mul_comm,← pow_mul]
    exact he
  refine (h.tiny_production_of_input hs hf (by positivity) (pow_le_one₀ hp.le hr.small) hn
    hs' hF hx hi).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (shellCost_pos hf.temperature hf.bound_pos m b.second_pos).le
      (sub_pos.mpr shellRatio_lt).le) hp.le)) (entropyScale_nonneg hF)

theorem SoftPart.inner_base (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : (n:ℝ)*r^16 ≤ 1) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ innerCost a m L b.betaTwo r * entropyScale F f :=
  SoftPart.inner_base_of_input h hs (hf.shellInput h) hr hn he hF hx hi

end FengWangKac.Boltzmann
