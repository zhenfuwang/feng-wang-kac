import FengWangKac.BoltzmannHSLqSob
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Canonical distributional gradients and lower bounds from all cluster points -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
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



theorem directional_unique {g' : Velocity → ℝ} (h : WeakDerivative f g v)
    (h' : WeakDerivative f g' v) : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq h.1 h'.1 fun ψ hψ hc => ?_
  exact neg_injective ((h.2 ψ hψ hc).symm.trans (h'.2 ψ hψ hc))

theorem SobolevSlice.unique (h : SobolevSlice f G) (h' : SobolevSlice f H) :
    G =ᵐ[volume] H := by
  have he (i : Fin 3) : ∀ᵐ v ∂volume, G v i = H v i := by
    filter_upwards [directional_unique (h.root (Higher.basis i)) (h'.root (Higher.basis i))]
      with v hv
    simpa [Higher.basis,EuclideanSpace.inner_single_right] using hv
  filter_upwards [ae_all_iff.mpr he] with v hv
  ext i
  exact hv i

theorem Weak.replace (h : Weak μ 𝒰 Vs V) (he : V =ᵐ[μ] W) :
    Weak μ 𝒰 Vs W := by
  have hm := MemLp.ae_eq he h.limit
  have hv : vec μ V = vec μ W :=
    Lp.ext ((vec_ae h.limit).trans (he.trans (vec_ae hm).symm))
  exact ⟨h.mem,hm,h.bound,by rw [← hv];exact h.tends⟩

theorem lower_of_ultra {a : ℝ≥0∞} {A : ℕ → ℝ≥0∞}
    (h : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      ∀ K, (∀ᶠ n in (𝒰 : Filter ℕ), A n ≤ K) → a ≤ K) :
    a ≤ liminf A atTop := by
  by_contra! he
  obtain ⟨K,hK,ha⟩ := exists_between he
  have hf : ∃ᶠ n in atTop, A n < K := frequently_lt_of_liminf_lt (h := hK)
  let L := (atTop : Filter ℕ) ⊓ principal {n | A n < K}
  haveI : L.NeBot := frequently_iff_neBot.mp hf
  apply ha.not_ge
  refine h (Ultrafilter.of L) ((Ultrafilter.of_le L).trans inf_le_left) K ?_
  have hl : (Ultrafilter.of L : Filter ℕ) ≤ principal {n | A n < K} :=
    (Ultrafilter.of_le L).trans inf_le_right
  filter_upwards [le_principal_iff.mp hl] with n hn
  exact (show A n < K from hn).le

end Continuation.Viscosity
end FengWangKac.Boltzmann
