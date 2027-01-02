import FengWangKac.BoltzmannTransverseMassSine
import FengWangKac.BoltzmannTransverseMassEstimate

/-! # From inverse angular separation to averaged slab intersections -/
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

def inverse (x : Velocity) (e : Direction) (a : ℝ) (w : Velocity) :=
  (max a (sine e (incoming (x,w))))⁻¹

def AngularBound (g : Velocity → ℝ) (x : Velocity) (a M : ℝ) : Prop :=
  ∀ e : Direction, Expected volume (fun w => g w * inverse x e a w) M

theorem Source.cut (h : Source g x) (ha : 0 < a) (hR : 0 < R)
    (hsin : AngularBound g x (a/R) M) (e : Direction) :
    (∫ z in strip (e:Velocity) R a, average g x R a z) ≤
      (16*stripCost*M) * R * a^2 := by
  let S := strip (e:Velocity) R a
  have hs := strip_meas (e:Velocity) R a
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      measure_closedBall_lt_top.ne)).integrable_indicator hs
  obtain ⟨hint,he⟩ := h.pair hi (measurable_const.indicator hs) R a
  have h₀ (w) :
      (∫ z in strip (incoming (x,w):Velocity) R a, S.indicator (fun _ => (1:ℝ)) z) =
        volume.real (S ∩ strip (incoming (x,w):Velocity) R a) := by
    rw [setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,inter_comm]
  have h₁ (z) : S.indicator (fun _ => (1:ℝ)) z * average g x R a z =
      S.indicator (average g x R a) z := by
    by_cases hz : z ∈ S <;> simp [hz]
  simp_rw [h₁] at he
  rw [integral_indicator hs] at he
  have ht := strip_pos
  have hu := (hsin e).scale (by positivity : 0 ≤ 16*stripCost*R*a^2)
  refine he.trans_le ((integral_mono hint hu.integrable ?_).trans (hu.le.trans_eq ?_))
  · intro w
    dsimp only
    rw [h₀]
    exact (mul_le_mul_of_nonneg_left (angle_bound e (incoming (x,w)) ha hR)
      (h.nonneg _)).trans_eq (by unfold inverse; ring)
  ring

theorem Source.crossings (h : Source g x) (ha : 0 < a) (hR : 0 < R)
    (hM : 0 < M) (hs : AngularBound g x (a/R) M) :
    Expected volume (fun z => (average g x R a z)^2) ((16*stripCost*M) * R * a^2) :=
  h.square (by have := strip_pos; positivity) (h.cut ha hR hs)

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
