import FengWangKac.BoltzmannTransverseDecayRestrict

/-! # A signed return estimate after integration over the partners -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace TransverseDecay
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)

theorem aggregate (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hγ : VerySoft γ) (hf : Density f)
    (hp : Probe r (CapMass.cap r))
    (hZ : Z = sample (CapMass.cap r) f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖)
    (hw : Transverse.Partners f g x X M (128*B) κ (L*r))
    (hkm : M^2 ≤ K) (hρ : L*r ≤ 1/(2*M)) (he' : -(γ+ν₀) ≤ κ) (hk : 0 < κ) (ha : 6*α = ν₀)
    (hc : ∀ A ∈ Icc J Z₁, Allowance (CapMass.cap r) f x r A (Z₁^3) (C*E) E U)
    (hC : 0 ≤ C) (hu' : U ≤ E*Z₁^ν₀)
    (hK : 1 ≤ K) (hJ : 16*X*K ≤ J) (hz : J ≤ Z₁) (hz' : Z₁^6*r = 1)
    (hlr : 16*L*r ≤ 1) (hlz : 16*L ≤ Z₁^3)
    (hE' : (∫ v in closedBall x (32*X*K*r), f v) ≤ 2*E)
    (hw' : ∀ v, ‖v-x‖ ≤ 32*X*K*r → sample (CapMass.cap r) f v ≤ 4^n*Z)
    (hB : 1 ≤ B) (hP : CapMass.Growth f (L*r) B κ) (hJL : L = J^6)
    (hi : Integrable (fun e : Event => product f f e.1 * move (CapMass.cap r) x e.1 e.2) (full b γ).law) :
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move (CapMass.cap r) x e.1 e.2 ∂(full b γ).law) ≤
      factor G C * E * (toll B κ α * L^(-α)) +
        (M^3)⁻¹/(8*X)^3*r^ν₀ * ((K/M*r)^(-ν₀) *
          (Transverse.toll D M (128*B) κ n l ν₀/K^3 * E - bandFloor l ν₀/4 * Z)) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hM := hw.radius
  have hj : 16 ≤ J := by linarith only [hJ,one_le_mul_of_one_le_of_one_le hX' hK]
  have hL : 16*J ≤ L := (long hj).trans_eq hJL.symm
  have hα : 0 < α := by linarith only [ha,hb.exponent.1]
  have hG := zero_lt_one.trans_le hg.size
  have hE := (hc J ⟨le_rfl,hz⟩).prox
  have hr := hp.radius
  have hl : 0 < L := by linarith
  have hlr' : L*r < 1 := by linarith
  have ht : 2*(K/M*r) ≤ 1 := by
    have hh : 2*(K/M) ≤ 16*L := by nlinarith [div_le_self (by positivity : 0 ≤ K) hM]
    linarith only [hlr,mul_le_mul_of_nonneg_right hh hr.le]
  obtain ⟨h₁,hprice⟩ := sum hf hB hk hα hP hr hl le_rfl hlr'.le x
  have h₃ := hw.excess_bound hf hK hr (enough hX' hK hJ hJL hlz hz' hr)
    hE' hZ' hw' hb.lower_pos hb.upper_pos ν₀
  have h₄ := outer_int hi
  let S₀ := (closedBall x (L*r))ᶜ
  have h₅ := (h₃.integrable.integrableOn (s := S₀)).const_mul ((K/M*r)^(-ν₀))
  have hb' := factor_pos hG hC
  rw [Frozen.outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae (h₄.integrableOn.const_mul _) ((h₁.const_mul
    (factor G C * E * r^α)).add (h₅.const_mul ((M^3)⁻¹/(8*X)^3*r^ν₀))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w he
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at he
    exact partner_bound hb hg hγ hf hp hZ hZ' hX hw hkm hu he' ha hc hC hu' hK hJ hz hz' ht
      (by rw [← hJL]; exact he.le)
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul _) (h₅.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul, outside hw hρ h₃.integrable,
    mul_assoc (factor G C * E) (r^α)]
  exact add_le_add (mul_le_mul_of_nonneg_left hprice (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃.le (by positivity)) (by positivity))

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
