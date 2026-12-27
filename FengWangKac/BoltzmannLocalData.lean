import FengWangKac.BoltzmannForwardStep

/-! # A common time interval for the regularized evolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

structure LocalData (b : Angular) (γ a : ℝ) (f : Velocity → ℝ) where
  β : ℝ → ℝ
  ν : ℝ
  θ : ℝ
  c : ℝ
  C : ℝ
  m : ℝ
  L : ℝ
  Λ : ℝ
  R : ℝ
  T : ℝ
  power : PowerAngles b β ν θ c C
  soft : VerySoft γ
  gaussian : MaxwellBounds a Λ
  floor_pos : 0 < m
  one : 1 ≤ L
  time_pos : 0 < T
  smooth : ContDiff ℝ 3 f
  lower : ∀ v, 2*m ≤ f v
  initial : ∀ v, jetEnergy f v ≤ R
  growth : R + T*(1+jetCost b ν θ c C γ a m Λ L) ≤ L^2
  loss : T*(lowCost a γ Λ (9*L)*b.betaTwo) ≤ m

theorem localData_exists (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ)
    (ha : 0 < a) (hf : Cubic f m L) : Nonempty (LocalData b γ a f) := by
  obtain ⟨Λ,hM⟩ := maxwell_bounds ha
  let R := ((wordsThrough 3).card : ℝ) * L^2
  have hR : 0 ≤ R := by unfold R; positivity
  let M := 1 + √R
  have hM' : 1 ≤ M := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hx : R + 1 ≤ M^2 := by
    unfold M
    nlinarith [Real.sq_sqrt hR,Real.sqrt_nonneg R]
  let u := 1+jetCost b ν θ c C γ a (m/2) Λ M
  let d := lowCost a γ Λ (9*M) * b.betaTwo
  have hm := half_pos hf.floor_pos
  have hu : 0 < u := add_pos_of_pos_of_nonneg one_pos
    (jetCost_nonneg hb γ a hm hM.base.pos.le (zero_le_one.trans hM'))
  have hd : 0 ≤ d := mul_nonneg (lowCost_nonneg a γ hM.base.pos.le _) b.second_pos.le
  let T := min (1/u) ((m/2)/(1+d))
  have ht : 0 < T := lt_min (by positivity) (by positivity)
  refine ⟨⟨β,ν,θ,c,C,m/2,M,Λ,R,T,hb,hγ,hM,hm,hM',ht,hf.smooth,?_,?_,?_,?_⟩⟩
  · intro v
    linarith [hf.lower v]
  · exact fun v => jetEnergy_bound _ _ (fun I hi => hf.bound I hi v)
  · exact (add_le_add le_rfl ((le_div_iff₀ hu).mp (min_le_left _ _))).trans hx
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.le).trans
      ((le_div_iff₀ (show 0 < 1+d by positivity)).mp (min_le_right _ _))

namespace LocalData

variable (D : LocalData b γ a f)

def speedBound := lowCost a γ D.Λ (9*D.L) * b.betaTwo

def growthBound := 1 + jetCost b D.ν D.θ D.c D.C γ a D.m D.Λ D.L

def angles (ε : ℝ) := regularAngles b D.ν D.θ ε

def stepSize (ε : ℝ) := min ε (stepLimit (D.angles ε) γ a D.Λ D.L)

def grid (ε : ℝ) (n : ℕ) :=
  (forwardStep (D.angles ε) γ a (D.stepSize ε))^[n] f

theorem speed_nonneg : 0 ≤ D.speedBound :=
  mul_nonneg (lowCost_nonneg _ _ D.gaussian.base.pos.le _) b.second_pos.le

theorem growth_pos : 0 < D.growthBound :=
  add_pos_of_pos_of_nonneg one_pos (jetCost_nonneg D.power _ _ D.floor_pos
    D.gaussian.base.pos.le (zero_le_one.trans D.one))

theorem step_pos (hε : 0 < ε) : 0 < D.stepSize ε :=
  lt_min hε (stepLimit_pos _ _ _ D.gaussian.base.pos.le (zero_le_one.trans D.one))

theorem step_le (ε : ℝ) : D.stepSize ε ≤ ε := min_le_left _ _

theorem step_tendsto : Tendsto D.stepSize (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono fun _ hε => (D.step_pos hε).le)
    (Eventually.of_forall D.step_le)

@[simp] theorem grid_zero (ε : ℝ) : D.grid ε 0 = f := rfl

theorem grid_succ (ε : ℝ) (n : ℕ) :
    D.grid ε (n+1) = forwardStep (D.angles ε) γ a (D.stepSize ε) (D.grid ε n) :=
  Function.iterate_succ_apply' _ _ _

end LocalData

end FengWangKac.Boltzmann
