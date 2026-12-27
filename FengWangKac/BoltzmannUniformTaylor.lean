import FengWangKac.BoltzmannUniformStability

/-! # A quadratic remainder uniform over all bounded measurable unit tests -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem Clock.drift_le (h : Clock W L) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : VariationBound μ ν A) (P : UnitTest) :
    drift W P.val μ - drift W P.val ν ≤ 3*L*A := by
  rw [h.drift_eq P.property.1 P.property.2,h.drift_eq P.property.1 P.property.2,← mul_sub]
  unfold meanTest
  refine le_trans (b := L * (2*A + A)) (mul_le_mul_of_nonneg_left ?_ h.positive.le) (le_of_eq (by ring))
  linarith only [h.update_distance hd _ P.property.1 P.property.2,
    hd.symm _ P.property.1 P.property.2]

theorem Equation.drift_bound (e : Equation W curve) (h : Clock W L) (P : UnitTest)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖drift W P.val (curve t) - drift W P.val (curve s)‖ ≤ 6*L^2*‖t-s‖ := by
  haveI := e.prob s hs
  haveI := e.prob t ht
  have hv := e.variation h hs ht
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨(h.drift_le hv P).trans_eq (by ring),(h.drift_le hv.symm P).trans_eq (by ring)⟩

theorem Equation.taylor (e : Equation W curve) (h : Clock W L) (P : UnitTest) (ht : 0 ≤ t) :
    |meanTest (curve t) P.val - meanTest (curve 0) P.val - t * drift W P.val (curve 0)| ≤
      6*L^2*t^2 := by
  let a := drift W P.val (curve 0)
  let F (s : ℝ) := meanTest (curve s) P.val - s*a
  let G (s : ℝ) := drift W P.val (curve s) - a
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt F (G s) (Icc 0 t) s := by
    have ha : HasDerivAt (fun x : ℝ => x*a) a s := by simpa using (hasDerivAt_id' s).mul_const a
    exact ((e.weak _ _ P.property.1 P.property.2 s hs.1).sub ha.hasDerivWithinAt).mono
      (fun _ hx => hx.1)
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) : ‖G s‖ ≤ 6*L^2*t := by
    have hu := e.drift_bound h P le_rfl hs.1
    rw [sub_zero,Real.norm_of_nonneg hs.1] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hg
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simp only [F,zero_mul,sub_zero,Real.norm_of_nonneg ht,Real.norm_eq_abs,a] at he
  rw [sub_right_comm]
  exact he.trans_eq (by ring)

end Uniformization

end FengWangKac.Boltzmann
