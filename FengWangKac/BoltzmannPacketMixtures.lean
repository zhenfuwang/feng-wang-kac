import FengWangKac.BoltzmannPacketBalance

/-! # Closure of packet mixtures under linear combinations with nonnegative coefficients -/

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

def Mixture (B : ℝ) (f : Velocity → ℝ) := ∃ Λ, Sites Λ ∧ blend B Λ = f

theorem Mixture.add (hf : Mixture B f) (hg : Mixture B g) (hB : 1 ≤ B) :
    Mixture B (fun v => f v + g v) := by
  obtain ⟨Λ,hΛ,rfl⟩ := hf
  obtain ⟨Ω,hΩ,rfl⟩ := hg
  haveI := hΛ.finite
  haveI := hΩ.finite
  refine ⟨Λ+Ω,⟨inferInstance,ae_add_measure_iff.mpr ⟨hΛ.support,hΩ.support⟩,
    hΛ.weight.add_measure hΩ.weight⟩,?_⟩
  funext v
  exact integral_add_measure ((regular_shape B).integrable hB hΛ v)
    ((regular_shape B).integrable hB hΩ v)

theorem Mixture.mul (hf : Mixture B f) (hc : 0 ≤ c) : Mixture B (fun v => c*f v) := by
  obtain ⟨Λ,hΛ,rfl⟩ := hf
  haveI := hΛ.finite
  refine ⟨ENNReal.ofReal c • Λ,⟨⟨by rw [Measure.smul_apply,smul_eq_mul]; finiteness⟩,
    Measure.ae_smul_measure hΛ.support _,
    hΛ.weight.smul_measure ENNReal.ofReal_ne_top⟩,?_⟩
  funext v
  rw [blend,superpose,integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]
  rfl

theorem mixture_zero (hw : ‖w‖ ≤ 8) (B : ℝ) : Mixture B (fun v => shape B 0 (v-w)) := by
  have h : Site (0,w) := ⟨le_rfl,by simpa using hw,by simp⟩
  refine ⟨Measure.dirac (0,w),⟨inferInstance,?_,integrable_dirac (by finiteness)⟩,?_⟩
  · rw [ae_dirac_iff]
    · exact h
    · exact measurable_site
  funext v
  rw [blend,superpose,integral_dirac]

theorem mixture_thermal (ha : 0 < a) (he : 1/(2*a) = B) (hw : ‖w‖ ≤ 8) :
    Mixture B (thermal a w) := by
  have ht := thermalScale_pos ha
  convert (mixture_zero hw B).mul (by positivity : 0 ≤ thermalScale a * exp 1) using 1
  funext v
  rw [thermal,bell,he,shape_zero,← mul_assoc,mul_assoc (thermalScale a),← exp_add]
  simp

theorem mixture_candidate (hB : 1 ≤ B) (h : Budget B ε m z A) (ha : 0 < a)
    (he : 1/(2*a) = B) (hw : ‖w‖ ≤ 8) : Mixture B (candidate B ε m a z w) := by
  have h₀ := mixture_thermal ha he (show ‖(0:Velocity)‖ ≤ 8 by simp)
  have hc : Mixture B (core a z w) := (((h₀.add (mixture_thermal ha he h.shift_bound) hB).add
    (mixture_thermal ha he hw) hB).add (mixture_thermal ha he (by simpa : ‖-w‖ ≤ 8)) hB).mul
      (by norm_num : (0:ℝ) ≤ 1/4)
  have ht : Mixture B (tails B) := ⟨tailSites,tail_sites,rfl⟩
  exact (hc.add (ht.mul h.positive.le) hB).mul (by have := h.mass.1; positivity)

end Packets

end FengWangKac.Boltzmann
