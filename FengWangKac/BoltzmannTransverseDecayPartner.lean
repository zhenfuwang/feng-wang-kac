import FengWangKac.BoltzmannTransverseDecayBand

/-! # A uniform partner estimate on the full band of soft exponents -/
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

theorem soft_discount (hr : 0 < r) (hJ : 0 < J) (hZ : 0 < Z) (hz : Z^6*r = 1)
    (h : J ≤ Z) (hd : J^6*r ≤ d) (hκ : -κ ≤ k) (hk : k ≤ 0) (he : 6*α = ν₀) :
    ∃ A ≥ J, A ≤ Z ∧ A^6*r ≤ d ∧
      A^(-ν₀)*d^k ≤ r^α*(d^(-(κ+α))+1) := by
  have hd' := lt_of_lt_of_le (by positivity : 0 < J^6*r) hd
  have hj : J^6*r ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ.le h 6) hr.le).trans_eq hz
  obtain ⟨A,ha,ha'⟩ := root_scale hr (lt_min hd' zero_lt_one)
  refine ⟨A,scale_le hr ha.le ((le_min hd hj).trans_eq ha'.symm),
    scale_le hr hZ.le (ha'.trans_le ((min_le_right _ _).trans_eq hz.symm)),
    ha'.trans_le (min_le_left _ _),?_⟩
  have ht : A^(-ν₀) = r^α*(min d 1)^(-α) := by
    rw [← ha',Real.mul_rpow (by positivity) hr.le,← Real.rpow_natCast_mul ha.le,
      mul_left_comm,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]
    congr 1
    push_cast
    linarith
  rw [ht,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total d 1 with hu|hu
  · rw [min_eq_left hu,← Real.rpow_add hd']
    refine le_trans (Real.rpow_le_rpow_of_exponent_ge hd' hu (add_le_add le_rfl hκ)) ?_
    rw [show -α + -κ = -(κ+α) by ring]
    exact le_add_of_nonneg_right zero_le_one
  rw [min_eq_right hu,Real.one_rpow,one_mul]
  exact le_add_of_nonneg_of_le (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hu hk)

theorem partner_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r (CapMass.cap r))
    (hZ : Z = sample (CapMass.cap r) f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖) (hw : Transverse.Partners f g x X M B₁ j ρ)
    (hkm : M^2 ≤ K)
    (hν : ν₀ < 1) (he : -(γ+ν₀) ≤ κ) (ha : 6*α = ν₀)
    (hc : ∀ A ∈ Icc J Z₁, Allowance (CapMass.cap r) f x r A (Z₁^3) (C*E) E U)
    (hC : 0 ≤ C) (hu : U ≤ E*Z₁^ν₀)
    (hK : 1 ≤ K) (hJ : 16*X*K ≤ J) (hz : J ≤ Z₁) (hz' : Z₁^6*r = 1)
    (ht : 2*(K/M*r) ≤ 1) (hd : J^6*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      (factor G C * E * r^α) * FarDecay.weight x f κ α w +
      ((M^3)⁻¹/(8*X)^3*r^ν₀)*((K/M*r)^(-ν₀) * (g w * Transverse.excess f x K X r M D l ν₀ Z w)) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hj : 16 ≤ J := by linarith only [one_le_mul_of_one_le_of_one_le hX' hK,hJ]
  have hj' : 0 < J := by linarith
  obtain ⟨A,hA,hA',hd',ht'⟩ := soft_discount (κ := κ) (k := γ+ν₀) hp.radius hj' (hj'.trans_le hz) hz' hz hd
    (by linarith only [he]) (by linarith only [hγ.2,hν]) ha
  have hf' := hc _ ⟨hA,hA'⟩
  have hl := part_bound hb hg hγ hf hp hZ hZ' hX hw hkm hf' hK (hJ.trans hA)
    (long (hj.trans hA)) (by
      have h₀ : 1 ≤ A := by linarith
      exact (pow_le_pow_left₀ (by positivity) (by linarith : X*K ≤ A) 2).trans
        (pow_le_pow_right₀ h₀ (by decide))) ht hd'
  refine hl.trans (add_le_add ?_ le_rfl)
  have hi := fee_bound (by linarith : 1 ≤ A) hA' ⟨hb.exponent.1,hν⟩
    (zero_le_one.trans hg.size) hC hf'.prox hu
  have hn := mul_nonneg (factor_pos (zero_lt_one.trans_le hg.size) hC).le hf'.prox
  refine (mul_le_mul_of_nonneg_right hi
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg w))).trans ?_
  have ht'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (hf.nonneg w)) hn
  unfold FarDecay.weight
  linarith only [ht'']

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
