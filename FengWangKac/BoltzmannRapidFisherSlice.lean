import FengWangKac.BoltzmannRapidFisherCreation
import FengWangKac.BoltzmannFisherCreationSelection

/-! # A weighted slice with no loss in the time exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

open Partial.FisherCreation Relaxation

theorem slice_algebra (hν : 0 < ν₀) (ht : T ∈ Ioc (0:ℝ) 1)
    (hp : 0 ≤ P) (hi : (T/2)^(2/ν₀) * I ≤ K) (hd : G ≤ 4*I/T)
    (hm : ∀ ρ ∈ Ioc (0:ℝ) (1/2), H ≤ P*ρ^ν₀ * G + cost c₀ A₀ ρ * B) :
    T^(2/ν₀) * H ≤ P*(1/2:ℝ)^ν₀ * (4*2^(2/ν₀)*K) + cost c₀ A₀ (1/2)*B := by
  obtain ⟨ρ,hρ,he,hz⟩ := rescale₂ hν ht (right_mem_Ioc.mpr (by norm_num)) c₀ A₀
  have h := ht.1
  have hp' : 0 < T^(2/ν₀) := by positivity
  refine (mul_le_mul_of_nonneg_left (hm ρ hρ) hp'.le).trans ?_
  rw [mul_add,← mul_assoc _ (cost _ _ _),cost,hz,he]
  refine add_le_add ?_ le_rfl
  rw [Real.div_rpow h.le (by norm_num),div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hi
  suffices T^(2/ν₀) * (T*G) ≤ 4*2^(2/ν₀)*K by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this
      (by positivity : 0 ≤ P*(1/2:ℝ)^ν₀))
    ring
  linarith only [hi,mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mp hd) hp'.le]

theorem slice (j : ℕ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ k : ℕ, 0 < k ∧ 2*(j+1) ≤ k ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
    ∃ P > (0:ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      VerySoft γ → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ∈ Ioc (0:ℝ) 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment k (u t) ≤ B) →
      (∀ t ∈ Icc 0 T, Expected volume (fun x => u t x^3) B) →
      ∃ s ∈ Icc (T/2) T, T^(2/ν₀)*PowerWeight.info j (u s) ≤ P := by
  obtain ⟨i,hi,he⟩ := creation hb
  have hν := hb.exponent.1
  obtain ⟨n,hn⟩ := exists_nat_gt (((2*(j+1)+3 : ℕ):ℝ)/ν₀)
  have hk := ((div_lt_iff₀ hν).mp hn).le
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro hz
    rw [hz,Nat.cast_zero] at hn
    exact (not_lt_of_ge (by positivity)) hn)
  let k := i + order j n + 2*(j+1)
  have hp : 0 < k := by unfold k; omega
  refine ⟨k,hp,by unfold k; omega,?_⟩
  intro c₀ A₀ B hc ha hB
  obtain ⟨K,hK,h⟩ := he c₀ A₀ B hc ha hB
  let P := UniformScore.factor c₀ A₀ l ν₀ * 2^3
  have hP : 0 < P := mul_pos (factor_pos hc hb.lower_pos _ _) (by norm_num)
  have := cost_nn c₀ A₀ (1/2)
  have := amount_pos hB
  refine ⟨P*(1/2:ℝ)^ν₀ * (4*2^(2/ν₀)*K) + cost c₀ A₀ (1/2)*amount B,by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hT hl hm h₃
  have hm' (t) (ht : t ∈ Icc 0 T) {p : ℕ} (h : p ≤ k) : moment p (u t) ≤ B :=
    (Uniform.moment_le (hu.slice _ ht) hp h).trans (hm _ ht)
  have hh : T/2 ∈ Icc (0:ℝ) T := ⟨(half_pos hT.1).le,half_le_self hT.1.le⟩
  have hx := h hγ hg hd hu hT.2 hl (fun r hr => hm' r hr (by unfold k; omega)) h₃ _ hh
  obtain ⟨s,hs,hs'⟩ := cheap_slice hu hb hγ hg hd hT.1 le_rfl
  have hz : s ∈ Icc (0:ℝ) T := ⟨hh.1.trans hs.1,hs.2⟩
  refine ⟨s,hs,slice_algebra hν hT hP.le hx hs' (fun ρ hρ => ?_)⟩
  exact weighted_local j (hu.slice _ hz) hc ha (hl _ hz) hγ hb hρ hn' hk
    (hm' _ hz (by unfold k; omega)) (h₃ _ hz)

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
