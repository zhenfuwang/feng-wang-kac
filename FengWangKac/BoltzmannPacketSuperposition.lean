import FengWangKac.BoltzmannPacketAdmissible

/-! # Differentiating a continuum of translated packet profiles -/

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

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem Regular.translated (hP : Regular B P₀) (v : Velocity) :
    Continuous (fun a : ℝ × Velocity => P₀ a.1 (v-a.2)) :=
  hP.smooth.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))

theorem Regular.integrable (hP : Regular B P₀) (hB : 1 ≤ B) (hΛ : Sites Λ) (v : Velocity) :
    Integrable (fun a => P₀ a.1 (v-a.2)) Λ := by
  obtain ⟨C,_,hC⟩ := hP.majorant hB
  exact (hΛ.weight.const_mul (C * exp (-(1/512)*‖v‖^2))).mono'
    (hP.translated v).aestronglyMeasurable (hΛ.support.mono fun a ha => hC a ha v)

theorem Regular.gaussian (hP : Regular B P₀) (hB : 1 ≤ B) (hΛ : Sites Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖superpose Λ P₀ v‖ ≤ C * exp (-(1/512)*‖v‖^2) := by
  obtain ⟨C,hc,hC⟩ := hP.majorant hB
  have hp : 0 ≤ ∫ a, charge a ∂Λ := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨C*(∫ a, charge a ∂Λ),by positivity,fun v => ?_⟩
  refine le_trans (norm_integral_le_of_norm_le
    (hΛ.weight.const_mul (C * exp (-(1/512)*‖v‖^2))) (hΛ.support.mono fun a ha => hC a ha v)) ?_
  rw [integral_const_mul]
  exact le_of_eq (by ring)

theorem Regular.derivative [CompleteSpace E] (hP : Regular B P₀) (hB : 1 ≤ B) (hΛ : Sites Λ)
    (v : Velocity) :
    HasFDerivAt (superpose Λ P₀) (superpose Λ (fun R => fderiv ℝ (P₀ R)) v) v := by
  obtain ⟨C,hc,hC⟩ := hP.next.majorant hB
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w (a : ℝ × Velocity) => P₀ a.1 (w-a.2))
    (F' := fun w a => fderiv ℝ (P₀ a.1) (w-a.2)) (μ := Λ) (x₀ := v) one_pos
    (Eventually.of_forall fun w => (hP.translated w).aestronglyMeasurable)
    (hP.integrable hB hΛ v) (hP.next.translated v).aestronglyMeasurable
    ?_ (hΛ.weight.const_mul C) ?_
  · filter_upwards [hΛ.support] with a ha w _
    refine (hC a ha w).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact mul_le_of_le_one_right hc (exp_le_one_iff.mpr (by nlinarith))
  filter_upwards with a w _
  have hd := (hP.slice a.1).differentiable (by simp) (w-a.2)
  simpa only [ContinuousLinearMap.comp_id] using
    hd.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const a.2)

theorem Regular.fderiv [CompleteSpace E] (hP : Regular B P₀) (hB : 1 ≤ B) (hΛ : Sites Λ) :
    fderiv ℝ (superpose Λ P₀) = superpose Λ (fun R => fderiv ℝ (P₀ R)) :=
  funext fun v => (hP.derivative hB hΛ v).fderiv

end Packets

end FengWangKac.Boltzmann
