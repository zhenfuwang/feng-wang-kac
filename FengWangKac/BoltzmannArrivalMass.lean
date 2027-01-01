import FengWangKac.BoltzmannArrivalCone

/-! # Quadratic mass decay in forward and two-sided time intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

open Partial.Smoothing

theorem forward_mass (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hL : 0 < L) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*r^A →
      ∀ w, Morrey.mass w (L*r) (u t) ≤ ε*r^2 := by
  let C := L^3*Packets.radialMass 0
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Packets.radialMass_nonneg _)
  let x := ε/exp 1/2
  have hx : 0 < x := by unfold x; positivity
  let c := x/(C+1)
  have hc : 0 < c := by unfold c; positivity
  have hp : c*C ≤ x := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hc.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨d,hd,hh⟩ := forward (version_limit hl) hs ha he hH hc hx
  refine ⟨d,hd,fun r hr t ht hτ w => ?_⟩
  have h₀ := hr.1
  have ht' := hs.trans ht
  have hv := version_density hl ht'
  have hm : Morrey.mass w (L*r) (u t) = Morrey.mass w (L*r) (version S φ t) :=
    integral_congr_ae (version_eq hl ht').symm.indicator
  rw [hm]
  have hi := average_tail ((version_limit hl).density _ ht') (mul_pos hL h₀) (div_pos hc h₀) w
  refine (Backward.mass_le hv (mul_pos hL h₀) le_rfl w).trans
    ((mul_le_mul_of_nonneg_left (hi.trans (add_le_add_left (hh r hr t ht hτ) _)) (exp_pos _).le).trans ?_)
  have hu : c/r*((L*r)^3*Packets.radialMass 0) ≤ x*r^2 :=
    (show _ = c*C*r^2 by unfold C; field_simp).trans_le
      (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (exp_pos _).le).trans_eq ?_
  unfold x
  field_simp
  ring

theorem bilateral (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hP : RightPeak.Powers γ ν₀ A) (hs : 0 ≤ s) (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ 0, |t-s| ≤ H*r^A →
      ∀ w, Morrey.mass w r (u t) ≤ ε*r^2 := by
  obtain ⟨d₁,h₁,hf⟩ := forward_mass hl hs hP.pos hP.kinetic hH one_pos hε
  obtain ⟨d₂,h₂,hb'⟩ := LeftPeak.backward_mass hl hb hP hs hH hε
  refine ⟨min d₁ d₂,lt_min h₁ h₂,fun r hr t ht hτ => ?_⟩
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr.2
  rcases le_total s t with hh|hh
  · simpa only [one_mul] using hf r ⟨hr.1,h₃⟩ t hh ((le_abs_self _).trans hτ)
  exact hb' r ⟨hr.1,h₄⟩ t ⟨ht,hh⟩ (by linarith [(abs_le.mp hτ).1])

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
