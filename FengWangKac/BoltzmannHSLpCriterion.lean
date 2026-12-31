import FengWangKac.BoltzmannHSLpPower

/-! # An integral criterion for the full classical and particle conclusions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem classical_iff (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    (∀ T > 0, PowerBudget u (-2-γ) T) ↔
      ∃ q, q 0 = f ∧ GlobalClassical b γ q := by
  have hp (T) (hT : 0 < T) :=
    h.power_iff_ceiling hf hb hg hd (sub_pos.mpr S.below) (by ring) hT
  constructor
  · intro hu
    obtain ⟨q,hq,hq',_⟩ := h.global_of_ceilings hf hb hg hd
      (fun T hT => (hp T hT).mp (hu T hT))
    exact ⟨q,hq'.initial,hq⟩
  rintro ⟨q,hi,hq⟩ T hT
  obtain ⟨c,K,r,B,hr⟩ := hq.estimates (hi.symm ▸ hf) hb S.soft hT.le
  exact (hp T hT).mpr ((h.bounded_iff hf hb hT).mpr ⟨q,c,K,r,B,hi,hr⟩)

theorem conclusions_iff (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    (∀ T > 0, PowerBudget u (-2-γ) T) ↔
      ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
        ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro hu
    exact h.global_of_ceilings hf hb hg hd (fun T hT =>
      (h.power_iff_ceiling hf hb hg hd (sub_pos.mpr S.below) (by ring) hT).mp (hu T hT))
  rintro ⟨q,hq,hq',_⟩
  exact (h.classical_iff hf hb hg hd).mpr ⟨q,hq'.initial,hq⟩

end Scheme.Limit

/-- The weak trajectory, its relaxation, and its agreement with the
classical evolution on some initial interval are unconditional.
A locally integrable majorant of the indicated power of the essential
maximum is necessary and sufficient for global classical continuation.
In that case the particle estimates hold for the original kernel. -/
theorem global_criterion (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, DissipativeSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∃ τ > (0:ℝ), ∃ q c K r B, q 0 = f ∧ LogSolution b γ q τ c K r (L+1) B ∧
        Classical b γ q τ ∧ VerySoftRates b γ q τ K r (L+1) ∧
        ∀ t ∈ Icc 0 τ, u t =ᵐ[volume] q t) ∧
      ((∀ T > 0, PowerBudget u (-2-γ) T) ↔ ∃ q, q 0 = f ∧ GlobalClassical b γ q) ∧
      ((∀ T > 0, PowerBudget u (-2-γ) T) ↔
        ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  obtain ⟨τ,hτ,hq⟩ := h.strong_initial hf hb zero_lt_one
  exact ⟨u,h.dissipative,h.relaxes hb,⟨τ,hτ.1,hq⟩,h.classical_iff hf hb hg hd,
    h.conclusions_iff hf hb hg hd⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
