import FengWangKac.BoltzmannQuadraticComparison

/-! # Uniqueness of bounded-energy weak Maxwell solutions without angular cutoff -/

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

variable {M' : ℝ}

theorem MaxwellWeak.contraction (h : MaxwellWeak b m M) (h' : MaxwellWeak b m' M')
    (hf : b.Folded) (hA : 0 ≤ A)
    (h₀ : ∀ ξ, ‖fourier (m 0) ξ - fourier (m' 0) ξ‖ ≤ A*‖ξ‖^2)
    (ht : 0 ≤ t) (ξ : Velocity) :
    ‖fourier (m t) ξ - fourier (m' t) ξ‖ ≤ A*‖ξ‖^2 := by
  have he := angleCut_limit hf
  have hl : Tendsto (fun ε =>
      (A+quadraticCost (angleCut b ε) b b M M'*t)*‖ξ‖^2) (𝓝[>] (0:ℝ)) (𝓝 (A*‖ξ‖^2)) := by
    have hh : Continuous (fun x : ℝ =>
        (A+96*(M*(b.betaTwo-x)+M'*(b.betaTwo-x))*t)*‖ξ‖^2) := by fun_prop
    simpa only [Function.comp_def,sub_self,mul_zero,zero_add,zero_mul,add_zero,quadraticCost] using
      (hh.tendsto _).comp he
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_good_cut hf] with ε hε
  exact h.quadratic_comparison h' hf hf hε.cutoff (angleCut_le b ε) (angleCut_le b ε)
    hA h₀ ht ξ

theorem MaxwellWeak.unique (h : MaxwellWeak b m M) (h' : MaxwellWeak b m' M')
    (hf : b.Folded) (h₀ : m 0 = m' 0) (ht : 0 ≤ t) : m t = m' t := by
  haveI := h.prob t ht
  haveI := h'.prob t ht
  apply fourier_ext
  intro ξ
  have he := h.contraction h' hf (le_refl 0) (by simp [h₀]) ht ξ
  rw [zero_mul] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

theorem LaplaceBound.wild_weak [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : b.Cutoff) : MaxwellWeak b (wildCurve b μ) τ := by
  apply (wild_solution hb).to_weak hb
  · intro s hs
    haveI := wild_prob (μ := μ) hb hs
    exact (h.wild hb hs).finite_energy
  intro s hs
  haveI := wild_prob (μ := μ) hb hs
  exact (h.wild hb hs).temperature_le

theorem LaplaceBound.wild_cauchy [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (he : GoodCut b ε) (hd : GoodCut b δ) (hl : δ ≤ ε) (ht : 0 ≤ t) (ξ : Velocity) :
    ‖fourier (wildCurve (angleCut b ε) μ t) ξ - fourier (wildCurve (angleCut b δ) μ t) ξ‖ ≤
      96*τ*angleTail b ε*t*‖ξ‖^2 := by
  have hh := (h.wild_weak he.cutoff).quadratic_comparison (h.wild_weak hd.cutoff)
    (angleCut_folded he.folded _) (angleCut_folded hd.folded _) he.cutoff (fun _ => le_rfl)
    (he.mono hd hl) (le_refl 0) (by simp [wild_zero]) ht ξ
  simp only [quadraticCost,sub_self,mul_zero,zero_add] at hh
  rw [mul_assoc 96 τ]
  refine hh.trans ?_
  unfold angleTail
  have hτ := h.nonnegative
  have hb := Angular.beta_mono (angleCut_le b δ)
  gcongr

end FengWangKac.Boltzmann
