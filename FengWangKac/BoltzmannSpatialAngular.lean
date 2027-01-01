import FengWangKac.BoltzmannSpatialError

/-! # Integration of the commutator against the singular angular measure -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

def fractional (b : Angular) (q : ℝ) := ∫ s, s^q ∂angleMeasure b

def cost (b : Angular) (γ M δ q R r : ℝ) :=
  2*M*size r * (6*M*Morrey.price γ*fractional b q*r^(δ-q)*R^(3+γ+q) +
    36*M*moment b*R^γ)

theorem rate_cost (hb : PowerAngles b β ν₀ (π/2) l D)
    (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hr : 0 < r) (hM : 0 < M) :
    Expected (angleMeasure b) (fun s => 2*M*size r * rate γ M δ q R r s)
      (cost b γ M δ q R r) := by
  have hf := firstMoment hb (hν.trans_le hq.2)
  have ha := hR.1
  have hm := Morrey.price_nonneg γ
  have hz : 0 ≤ 2*M*size r := by unfold size; positivity
  have hi : Expected (angleMeasure b) (fun s => s^q) (fractional b q) :=
    ⟨hb.moment hν,le_rfl⟩
  have hj : Expected (angleMeasure b) (fun s => s) (moment b) := ⟨hf.first,le_rfl⟩
  have hh := ((hi.scale (by positivity : 0 ≤ 6*M*Morrey.price γ*r^(δ-q)*R^(3+γ+q))).add
    (hj.scale (by positivity : 0 ≤ 36*M*R^γ))).scale hz
  refine (hh.mono_ae (by unfold rate; fun_prop) ?_ ?_).trans (le_of_eq (by unfold cost; ring))
  · filter_upwards [angleMeasure_range hb.folded] with s hs
    have ht := hs.1
    unfold rate
    positivity
  filter_upwards [angleMeasure_range hb.folded] with s hs
  rw [rate,Real.mul_rpow hs.1.le ha.le,Real.rpow_add ha,Real.rpow_add ha,
    Real.rpow_ofNat]
  exact le_of_eq (by ring)

theorem integrated (hf : Profile f M δ) (hp : Probe r ψ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (x : Velocity) :
    Expected ((angleMeasure b).prod drive)
      (fun z => |correction γ ψ f x z.1 z.2|) (cost b γ M δ q R r) :=
  Fisher.Temporal.joint (correction_meas hf.measurable hp γ x).abs (fun _ => abs_nonneg _)
    (rate_cost hb hR hq hν hp.radius hf.pos) ((angleMeasure_range hb.folded).mono
      fun _ hs => correction_cost hf hp hs hγ hR hq x)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
