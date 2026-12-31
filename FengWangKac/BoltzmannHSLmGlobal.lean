import FengWangKac.BoltzmannHSLmWeak

/-! # Global conservative weak solutions throughout the supercritical range -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



/-- Solutions use the full, angularly compensated collision form.
Integrability in the pair variable is recorded separately at each
time so that the equation cannot use a default zero integral there. -/
structure WeakSolution (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) : Prop where
  initial : u 0 = f
  joint : Measurable (Function.uncurry u)
  density : ∀ t ≥ 0, Density (u t)
  conserved : ∀ t ≥ 0, SameMoments (u t) f
  cubic : ∀ t ≥ 0, Expected volume (fun v => u t v ^ 3) (Fisher.cubicCap f)
  moments : ∀ k : ℕ, 0 < k → ∃ K > (0:ℝ), ∀ t ≥ 0, Expected volume (Relaxation.weight k (u t)) K
  time : ∃ K > (0:ℝ), ∀ s ≥ 0, ∀ t ≥ 0, velocityL1 (u s) (u t) ≤ K * |s-t|
  tests : ∀ t ≥ 0, ∀ ⦃ψ : Velocity → ℝ⦄ ⦃B : ℝ⦄, ContDiff ℝ 2 ψ → Curvature ψ B →
    Integrable (fun v => ψ v * u t v) ∧
    Integrable (fun p => Packets.variation b γ ψ p * product (u t) (u t) p) ∧
    Packets.WeakTest (fun r => velocityLaw (u r)) t (Packets.variation b γ ψ) ψ

theorem Scheme.Limit.solution {S : Scheme b γ f} (h : S.Limit φ u) :
    WeakSolution b γ f u := by
  refine ⟨h.initial,h.joint,h.density,fun _ => h.conserved,fun _ => h.cubic,h.moment,
    ⟨S.modulus,S.modulus_pos,fun _ hs _ ht => h.lipschitz hs ht⟩,?_⟩
  intro t ht ψ B hd hb
  exact ⟨(h.quadratic ht (curvature_growth hd hb)).1,
    (h.tested hd hb ht).1,h.weak ht hd hb⟩

/-- No existence or continuation hypothesis. Equality is allowed in
both the sphere criterion and the supercritical exponent condition. -/
theorem global_weak (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, WeakSolution b γ f u := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.solution⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
