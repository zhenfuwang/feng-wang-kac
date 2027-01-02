import FengWangKac.BoltzmannTransverseMassPlate

/-! # An averaged collision return with a free absorption parameter -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

open Kato.InteriorTrace Kato.InteriorTrace.RibbonPatch

def sectionMass (f : Velocity → ℝ) (x : Velocity) (P r : ℝ) (w : Velocity) :=
  (unitVol*r^3)⁻¹ *
    ∫ z in strip (incoming (x,w):Velocity) (4*P*r) (3*r), localBlur f x P r z

theorem section_le (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r) (hj : J ≤ P)
    (x w : Velocity) :
    (∫ v in plate x (incoming (x,w)) J r, f v) ≤ sectionMass f x P r w :=
  (le_inv_mul_iff₀ (mul_pos unitVol_pos (pow_pos hr 3))).mpr
    (plate_lower hf hP hr hj _ _)

def rate (D B j : ℝ) (n : ℕ) := 36 * 4^n * incidenceCost D B j / unitVol

theorem Source.sections (h : Source g x)
    (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r)
    (hρ : Expected volume (fun z => (average g x (4*P*r) (3*r) z)^2) (C * (4*P*r) * (3*r)^2))
    (hE : (∫ v in closedBall x (32*P*r), f v) ≤ 2*E) (hZ : 0 ≤ Z)
    (hz : ∀ v, ‖v-x‖ ≤ 32*P*r → sample (CapMass.cap r) f v ≤ 4^n*Z)
    (hs : 0 < s) :
    Expected volume (fun w => g w * sectionMass f x P r w)
      (E/s + s * (36*4^n*C/unitVol) * P * Z) := by
  have hv := unitVol_pos
  have h₁ := origin hf hP hr hE
  have h₂ : Measurable (localBlur f x P r) :=
    (blur_meas hf _ _).indicator measurableSet_closedBall
  have h₃ := h.young hρ h₁ h₂
    (fun z => indicator_nonneg (fun _ _ => (blur_mem hf _ _ _).1) z)
    (local_upper hf hP hr hZ hz) hs
  have h₄ := (h.pair h₁.integrable h₂ (4*P*r) (3*r)).1
  let q := fun w => g w * ∫ z in strip (incoming (x,w):Velocity) (4*P*r) (3*r), localBlur f x P r z
  have he : (fun w => g w * sectionMass f x P r w) = (fun w => (unitVol*r^3)⁻¹*q w) := by
    ext w
    unfold sectionMass q
    ring
  rw [he]
  refine ⟨h₄.const_mul _,?_⟩
  rw [integral_const_mul,inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  refine h₃.trans_eq ?_
  field_simp
  ring

theorem Distribution.sections (h : Distribution g x D B j ρ)
    (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r) (hρ : ρ ≤ (3*r)/(4*P*r))
    (hE : (∫ v in closedBall x (32*P*r), f v) ≤ 2*E) (hZ : 0 ≤ Z)
    (hz : ∀ v, ‖v-x‖ ≤ 32*P*r → sample (CapMass.cap r) f v ≤ 4^n*Z)
    (hs : 0 < s) :
    Expected volume (fun w => g w * sectionMass f x P r w)
      (E/s + s * rate D B j n * P * Z) :=
  h.source.sections hf hP hr (h.square (by positivity : 0 < 3*r)
    (by positivity : 0 < 4*P*r) hρ) hE hZ hz hs

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
