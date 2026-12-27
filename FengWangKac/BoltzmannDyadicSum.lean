import FengWangKac.BoltzmannDyadicScale

/-! # Summation of the close-pair contributions without an angular-cutoff dependence -/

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

theorem SoftPart.inner_induction_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n)
    (d : ℕ) (hd : (n:ℝ)*(r*shellRatio^d)^16 ≤ 1) :
    production W x f k ≤ innerCost a m L b.betaTwo r * entropyScale x f := by
  have hF := hx.entropy hS hf.density hf.bounds
  induction d generalizing W r with
  | zero =>
    rw [pow_zero,mul_one] at hd
    exact h.inner_base_of_input hs hf hr hn hd hF hx.symmetric (hf.finite h hS hx k)
  | succ d ih =>
    rcases le_total ((n:ℝ)*r^16) 1 with he|he
    · exact h.inner_base_of_input hs hf hr hn he hF hx.symmetric (hf.finite h hS hx k)
    have hr' := hr.mono (crowdFactor_pos hf.temperature hf.bound_pos).le
      (mul_pos hr.pos shellRatio_pos) (mul_le_of_le_one_right hr.pos.le shellRatio_lt.le)
    have hs' : BelowSpeed (W.near (r^4/2)) ((r*shellRatio)^4) := by
      rw [shell_half]; exact near_speed _ _
    rw [pow_succ' shellRatio d,← mul_assoc r] at hd
    have hu := ih (h.near (r^4/2)) hs' (hf.mono (W.near_le _)) hr' hd
    have hv := (h.far (r^4/2)).shell_production_of_input hs.shell (hf.mono (W.far_le _)) hr hn he hF hx.symmetric
      ((hf.mono (W.far_le (r^4/2))).finite (h.far _) hS hx k)
    rw [hf.partition h hS hx k (r^4/2)]
    exact (add_le_add hu hv).trans_eq (by rw [← add_mul,innerCost_step])

theorem SoftPart.inner_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production W x f k ≤ innerCost a m L b.betaTwo r * entropyScale x f := by
  obtain ⟨d,hd⟩ := dyadic_depth n r
  exact h.inner_induction_of_input hs hf hr hn hS hx k d hd

theorem SoftPart.inner_induction (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n)
    (d : ℕ) (hd : (n:ℝ)*(r*shellRatio^d)^16 ≤ 1) :
    production W x f k ≤ innerCost a m L b.betaTwo r * entropyScale x f :=
  SoftPart.inner_induction_of_input h hs (hf.shellInput h) hr hn hS hx k d hd

theorem SoftPart.inner (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production W x f k ≤ innerCost a m L b.betaTwo r * entropyScale x f :=
  SoftPart.inner_of_input h hs (hf.shellInput h) hr hn hS hx k

def softCost (a m L B : ℝ) :=
  let r := clusterRoot (crowdFactor a L)
  innerCost a m L B r + softLinearConstant a m L B (r^4)⁻¹

theorem RegularSlice.softCost_pos (hf : RegularSlice f a m L) (hB : 0 < B) :
    0 < softCost a m L B := by
  have hr := clusterRoot_scale (crowdFactor_pos hf.temperature hf.bound_pos).le
  exact add_pos (innerCost_pos hf.temperature hf.bound_pos _ hB hr.pos)
    (hf.linear_pos hB (by positivity))

/-- A single constant works down to the small-speed endpoint of the angular estimates. -/
theorem SoftPart.production_le (h : SoftPart b γ W K) (hf : RegularSlice f a m L)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production W x f k ≤ softCost a m L b.betaTwo * entropyScale x f := by
  let r := clusterRoot (crowdFactor a L)
  have hr := clusterRoot_scale (crowdFactor_pos hf.temperature hf.bound_pos).le
  have hp : 0 < r := hr.pos
  rw [h.partition hf hS hx k (r^4)]
  refine (add_le_add ((h.near (r^4)).inner (near_speed _ _) hf hr hn hS hx k)
    (h.outer hf (by positivity : 0 < r^4) hn hS hx k)).trans_eq ?_
  exact (add_mul _ _ _).symm

theorem soft_production (b : Angular) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (a m L : ℝ) :
    SoftProduction b γ a m L (softCost a m L b.betaTwo) := by
  intro n hn ε he f hf S R hs x hx k
  have hh := cutoff_frequency he.folded hγ he.range.1 he.range.2
  exact SoftPart.production_le ⟨he.folded,hl,hγ,cutoff_le _ _ _,cutoff_axial _ _ _,hh⟩
    hf hn hs hx k

end FengWangKac.Boltzmann
