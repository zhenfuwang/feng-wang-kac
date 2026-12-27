import FengWangKac.BoltzmannAdditiveEnergy
import FengWangKac.BoltzmannDecayingBalance
import FengWangKac.BoltzmannPortionLaplace
import FengWangKac.BoltzmannMaxwellRate

/-! # A uniform time estimate for additive centered kernels with a decaying coefficient -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def linearConstant (C a : ℝ) := additiveConstant (a/2) (linearMoment C a)

theorem linearConstant_pos (hC : 0 < C) (ha : 0 < a) : 0 < linearConstant C a :=
  additiveConstant_pos (half_pos ha) (linearMoment_nonneg hC.le _)

theorem GaussianCurve.additive_rate (hu : GaussianCurve u T c C a A)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hq : SolvesCutoff W u T)
    (hK : 0 < K) (hB : 0 < B) (hl : 0 < l)
    (he : ∀ t ∈ Icc 0 T, ∀ v w, |centered W (u t) (v,w)| ≤
      K*B*exp (-l*B*t)*(linearEnergy v+linearEnergy w)) :
    let y := hu.initial.boundedFlow hn hw T
    EntropyPair y (tensorDensity (u T)) ∧ normalizedEntropy y (tensorDensity (u T)) ≤
      (n:ℝ)⁻¹ * (exp (K*linearConstant C a/l)-1) := by
  have h₀ := left_mem_Icc.mpr hu.time
  have hp := linearConstant_pos (hu.bounds _ h₀).upper_pos (hu.bounds _ h₀).decay
  refine hu.decaying_rate hn hw hq (mul_pos hK hp).le hB.le hl ?_
  intro R hR t ht k
  have hs := lowEnergy_sector R n
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hR
  have hx := (hu.initial.portion_law (hu.density _ h₀) (hu.bounds _ h₀) hz).flow hs hn hw ht.1
  refine (hx.additive_production hs hn hw (hu.density t ht) (hu.slice t) (hu.bounds t ht)
    ((hu.bounds t ht).linear_moment (hu.density t ht))
    (show 0 < K*B*exp (-l*B*t) by positivity) (he t ht) k).trans_eq ?_
  unfold linearConstant
  ring

theorem CutoffSolution.additive_rate {X : ℝ → Configuration n → ℝ}
    (hX : CutoffSolution W (u 0) D r X) (hr : 0 < r)
    (hu : GaussianCurve u T c C a A) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hq : SolvesCutoff W u T) (hK : 0 < K) (hB : 0 < B) (hl : 0 < l)
    (he : ∀ t ∈ Icc 0 T, ∀ v w, |centered W (u t) (v,w)| ≤
      K*B*exp (-l*B*t)*(linearEnergy v+linearEnergy w)) :
    EntropyPair (X T) (tensorDensity (u T)) ∧ normalizedEntropy (X T) (tensorDensity (u T)) ≤
      (exp (K*linearConstant C a/l)-1)/(n:ℝ) := by
  have hs := hu.additive_rate hn hw hq hK hB hl he
  have heq := (hu.initial.bounded_solution hn hw).unique hX hu.initial.decay hr hn hw hu.time
  refine ⟨hs.1.congr_left heq,(normalizedEntropy_congr_left heq.symm _).trans_le
    (hs.2.trans_eq ?_)⟩
  rw [div_eq_mul_inv _ (n:ℝ),mul_comm (n:ℝ)⁻¹]

end FengWangKac.Boltzmann
