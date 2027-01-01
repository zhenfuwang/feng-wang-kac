import FengWangKac.BoltzmannFarDecayMotion

/-! # Exponents for critical mass propagation without initial inverse moments -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

structure Tuning (κ ν₀ : ℝ) where
  k : ℝ
  b : ℝ
  j : ℝ
  s : ℝ
  p : ℝ
  n : ℕ
  band : 0 < k
  radius : k+2 ≤ b
  far : b < j
  gains : b*κ+3 < 3*k
  discount : b*κ+3+k*ν₀ < j*ν₀
  weight : 0 < s
  near : 36*j+2*b*κ+3+k*ν₀ < s
  outer : 6*j < p
  remote : s < p*ν₀
  width : s+b*κ < 2*b*n
  index : 3 ≤ n

theorem tuning_offset (hq : 2 ≤ q) (hk : κ ∈ Ico (2:ℝ) 3) (hν : 0 < ν₀) (P : ℝ) :
    ∃ w₀ : Tuning κ ν₀, P < w₀.s ∧ w₀.b = w₀.k+q := by
  obtain ⟨k,hk'⟩ := exists_gt ((q*κ+3)/(3-κ))
  have hh := hk.1
  have hu := sub_pos.mpr hk.2
  have hk₀ : 0 < k := lt_trans (by positivity) hk'
  let b := k+q
  have hb : 1 < b := by unfold b; linarith
  obtain ⟨j,hj,hj'⟩ := exists_gt (max b ((b*κ+3+k*ν₀)/ν₀)) |>.imp
    fun _ h => max_lt_iff.mp h
  obtain ⟨s,hs,hs'⟩ := exists_gt (max (max 0 P) (36*j+2*b*κ+3+k*ν₀)) |>.imp
    fun _ h => max_lt_iff.mp h
  obtain ⟨p,hp,hp'⟩ := exists_gt (max (6*j) (s/ν₀)) |>.imp fun _ h => max_lt_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 3 ((s+b*κ)/(2*b)))
  have hn' := (max_lt_iff.mp hn).1.le
  exact ⟨⟨k,b,j,s,p,n,hk₀,by unfold b; linarith,hj,by unfold b; linarith only [(div_lt_iff₀ hu).mp hk'],
    (div_lt_iff₀ hν).mp hj',(max_lt_iff.mp hs).1,hs',hp,(div_lt_iff₀ hν).mp hp',
    (div_lt_iff₀' (by linarith : 0 < 2*b)).mp (max_lt_iff.mp hn).2,by exact_mod_cast hn'⟩,
    (max_lt_iff.mp hs).2,rfl⟩

theorem tuning (hk : κ ∈ Ico (2:ℝ) 3) (hν : 0 < ν₀) (P : ℝ) :
    ∃ w₀ : Tuning κ ν₀, P < w₀.s := by
  obtain ⟨w₀,h,_⟩ := tuning_offset (le_refl 2) hk hν P
  exact ⟨w₀,h⟩

theorem lower_power {F : ℝ → ℝ} (h : LocalMass.Power F α) (he : α < δ) (hε : 0 < ε) :
    ∀ᶠ Y in atTop, F Y ≤ ε*Y^δ := by
  obtain ⟨C,hC⟩ := h
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop (C/ε))] with Y hy hh
  rw [Real.rpow_sub hy] at hh
  rw [hC Y hy,mul_comm ε]
  exact (div_le_div_iff₀ hε (by positivity)).mp hh

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
