import FengWangKac.BoltzmannHSEaaRiesz
import FengWangKac.BoltzmannHSLqIntegrated
import FengWangKac.BoltzmannHSEoOrder

/-! # The endpoint estimate along the entire approximation scheme -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

theorem half_eq (hf : PositiveDensity f) (v : Velocity) :
    ‖halfGradient f v‖^2 = FisherAt f v := by
  rw [halfGradient,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hf.pos _).le]
  rfl

def weightedGradient (G : Velocity → Velocity) (x : Velocity) (α : ℝ) (v : Velocity) :=
  ‖G v‖^2*‖v-x‖^(-α)

def weightedMass (g : Velocity → ℝ) (x : Velocity) (α : ℝ) (v : Velocity) :=
  g v*‖v-x‖^(-(2+α))

theorem Scheme.riesz (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ R > (0:ℝ), ∀ n, ∀ t ≥ 0, ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m →
      Expected volume (weightedGradient (halfGradient (S.path n t)) x ν₀)
        (R*m^22*(1+S.dissipation n t)) ∧
      Expected volume (weightedMass (S.path n t) x ν₀) (R*m^22*(1+S.dissipation n t)) := by
  obtain ⟨K,_,hk⟩ := S.moments 2
  let M := max K (Fisher.information f)
  obtain ⟨R,hR,h⟩ := Nested.Endpoint.riesz hb hu M (Fisher.cubicCap f)
  refine ⟨R,hR,fun n t ht m hm x hx => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) M :=
    ⟨Relaxation.weight_int hs (by decide),(hk n t ht).trans (le_max_left _ _)⟩
  have hd := (Partial.Dominates.of_scheme S n).diss hb.folded (S.kinetic n) hs
  obtain ⟨h₁,h₃⟩ := h (S.kinetic n) hs h₂ (S.cubic n ht)
    ((S.information n ht).trans (le_max_right _ _)) m hm x hx
  have he : R*m^22*(1+Fisher.Center.diss b (exponent γ n) (S.path n t)) ≤
      R*m^22*(1+S.dissipation n t) := by
    unfold Scheme.dissipation
    gcongr
  rw [show weightedGradient (halfGradient (S.path n t)) x ν₀ =
    fun v => FisherAt (S.path n t) v*‖v-x‖^(-ν₀) by
      funext v; rw [weightedGradient,half_eq hs.density]]
  exact ⟨h₁.trans he,h₃.trans he⟩

end FengWangKac.Boltzmann.Continuation.Viscosity
