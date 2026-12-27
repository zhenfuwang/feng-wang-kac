import FengWangKac.BoltzmannMaxwellProduction
import FengWangKac.BoltzmannMaxwellRate

/-! # The sharp uniform-in-time Maxwell entropy bound, independent of the angular cutoff -/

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
open Sums JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem MaxwellParameters.uniform_rate (h : MaxwellParameters a τ B' δ r)
    (hu : GaussianCurve u T c C D A) (hb : b.Cutoff) (hq : SolvesCutoff (full b 0) u T)
    (hl : ∀ t, ∀ ht : t ∈ Icc 0 T, LaplaceBound ((hu.density t ht).law : Measure Velocity) (a+τ))
    (hn : 2 ≤ n) (hK : 0 < K) (hk : 0 < l)
    (he : ∀ t ∈ Icc 0 T, ∀ v w, |Boltzmann.centered (full b 0) (u t) (v,w)| ≤
      K*b.betaTwo*exp (-l*b.betaTwo*t)*energyWeight δ v*energyWeight δ w) :
    let y := hu.initial.boundedFlow hn (maxwell_frequency hb) T
    EntropyPair y (tensorDensity (u T)) ∧ normalizedEntropy y (tensorDensity (u T)) ≤
      (n:ℝ)⁻¹ * (exp (K*productConstant r (maxwellMoment a τ δ r)/l)-1) := by
  have hp := b.second_pos
  refine hu.decaying_rate hn (maxwell_frequency hb) hq
    (mul_nonneg hK.le (productConstant_pos _ _).le) hp.le hk ?_
  intro R hR t ht k
  refine (h.production_bound hu hb hl hn hR ht
    (show 0 < K*b.betaTwo*exp (-l*b.betaTwo*t) by positivity) (he t ht) k).trans_eq ?_
  ring

/-- The constant depends only on the two subgaussian parameters. The cutoff
frequency need not be bounded uniformly over the angular kernels. -/
theorem uniform_cutoff_maxwell (ha : 0 < a) (hτ : 0 ≤ τ) (hs : τ < a/2) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ], LaplaceBound μ τ →
      ∀ {b : Angular}, b.Folded → b.Cutoff →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {X : ℝ → Configuration n → ℝ} {C D : ℝ},
        CutoffSolution (full b 0) (smear a μ) C D X → 0 < D → ∀ {t : ℝ}, 0 ≤ t →
        EntropyPair (X t) (tensorDensity (wildDensity b a μ t)) ∧
        normalizedEntropy (X t) (tensorDensity (wildDensity b a μ t)) ≤ K/(n:ℝ) := by
  obtain ⟨B',δ,r,h⟩ := maxwell_parameters ha hτ hs
  obtain ⟨K,l,hK,hl,hc⟩ := h.centered
  let P := productConstant r (maxwellMoment a τ δ r)
  have hP : 0 < P := productConstant_pos _ _
  refine ⟨exp (K*P/l)-1,sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)),?_⟩
  intro μ hμ h₀ b hf hb n hn X C D hX hD t ht
  obtain ⟨he,hq,hu,hw⟩ := maxwell_continuum hb ha hτ h₀ ht
  have hr := h.uniform_rate hu hb hq (fun s hs' => by
    obtain ⟨_,_,hg⟩ := hw s hs'.1
    exact hg) hn hK hl (fun s hs' => hc h₀ hf hb hs'.1)
  rw [← he] at hX
  have heq := (hu.initial.bounded_solution hn (maxwell_frequency hb)).unique hX
    hu.initial.decay hD hn (maxwell_frequency hb) ht
  refine ⟨hr.1.congr_left heq,(normalizedEntropy_congr_left heq.symm _).trans_le
    (hr.2.trans_eq ?_)⟩
  rw [div_eq_mul_inv _ (n:ℝ),mul_comm (n:ℝ)⁻¹]

end FengWangKac.Boltzmann
