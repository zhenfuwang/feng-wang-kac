import FengWangKac.BoltzmannPairLimitReverse
import FengWangKac.BoltzmannHSLtEmpirical

/-! # Empirical tests at almost all times characterize uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


theorem EmpiricalL2.congr (h : EmpiricalL2 Z u s) (he : u s =ᵐ[volume] q s) :
    EmpiricalL2 Z q s := by
  intro ψ hc hb
  have hr : (∫ v, ψ v * u s v) = ∫ v, ψ v * q s v :=
    integral_congr_ae (he.mono fun _ h => congrArg (_ * ·) h)
  rw [← hr]
  exact h ψ hc hb

theorem empirical_congr (he : u s =ᵐ[volume] q s)
    (h : EmpiricalConvergence (family Z s) (u s)) :
    EmpiricalConvergence (family Z s) (q s) := by
  intro ψ hc hb ε hε
  have hr : (∫ v, ψ v * u s v) = ∫ v, ψ v * q s v :=
    integral_congr_ae (he.mono fun _ h => congrArg (_ * ·) h)
  rw [← hr]
  exact h ψ hc hb ε hε

theorem iff_empirical_l2 (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
      ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), EmpiricalL2 (particles hf.slice hb.folded hγ) u s := by
  rw [iff_weak_pair hP hf hb hγ]
  constructor
  · intro hp
    have he := (WeakPairLimitAE.upgrade hf.slice hb.folded hγ hP.density hp).version hP
    filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with s hs ht
    have ht' := (mem_Ioi.mp ht).le
    exact (hs.weak.variance (version_density hP ht') hf.amplitude hf.decay
      (fun n hn => LongTime.law hf.slice hb.folded hγ hn ht')).congr (version_eq hP ht')
  intro hp
  filter_upwards [hp,ae_restrict_mem measurableSet_Ioi] with s hs ht
  have ht' := (mem_Ioi.mp ht).le
  have h := (hs.congr (version_eq hP ht').symm).concentrates
    (family_law hf.slice hb.folded hγ ht').1
  exact ((empirical_to_pair (version_density hP ht')
    ((version_limit hP).density _ ht').measurable hf.slice hb.folded hγ ht' h).congr
      (version_eq hP ht')).weak

theorem iff_empirical (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
      ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
        EmpiricalConvergence (family (particles hf.slice hb.folded hγ) s) (u s) := by
  constructor
  · intro h
    filter_upwards [(iff_empirical_l2 hP hf hb hγ).mp h,ae_restrict_mem measurableSet_Ioi]
      with s hs ht
    exact hs.concentrates (family_law hf.slice hb.folded hγ (mem_Ioi.mp ht).le).1
  intro h
  apply transfer hP hf hb hγ
  filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with s hs ht
  have ht' := (mem_Ioi.mp ht).le
  have he := empirical_congr (version_eq hP ht').symm hs
  exact ((empirical_to_pair (version_density hP ht')
    ((version_limit hP).density _ ht').measurable hf.slice hb.folded hγ ht' he).congr
      (version_eq hP ht')).weak

end Continuation.PairLimit
end FengWangKac.Boltzmann
