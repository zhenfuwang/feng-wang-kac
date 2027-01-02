import FengWangKac.BoltzmannMassWindowsOccupation

/-! # Detecting persistence on an arbitrary multiplicatively dense family of radii -/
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
namespace MassWindows
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)

def Grid (S₁ : Set ℝ) (a B : ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) a, ∃ R ∈ S₁, r ≤ R ∧ R ≤ B*r

theorem binary (ha : 0 < a) : Grid {R : ℝ | ∃ n : ℕ, R = a/2^n} a 2 := by
  intro r hr
  have hr' := hr.1
  have he : ∃ n : ℕ, a ≤ (2:ℝ)^n*r := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually (eventually_gt_atTop (a/r))).exists
    exact ⟨n,((div_lt_iff₀ hr').mp hn).le⟩
  cases hn : Nat.find he with
  | zero =>
    have h := Nat.find_spec he
    rw [hn,pow_zero,one_mul] at h
    exact ⟨a,⟨0,by simp⟩,hr.2,by linarith⟩
  | succ n =>
    have h := Nat.find_spec he
    have hh := Nat.find_min he (show n < Nat.find he by omega)
    rw [hn,pow_succ] at h
    refine ⟨a/2^n,⟨n,rfl⟩,(le_div_iff₀ (by positivity)).mpr ?_,
      (div_le_iff₀ (by positivity)).mpr ?_⟩ <;> linarith

theorem Occupied.grid {E : Set ℝ} (hl : S.Limit φ u)
    (hs : 0 ≤ s) (hd : 0 < d) (hK : 0 < K) (hB : 1 ≤ B)
    (hk : 0 < κ) (hν : 0 < ν) (hg : Grid E a B)
    (h : Occupied u s T κ ν a d K) :
    ∃ R ∈ E, 0 < R ∧ d*R^ν ≤ K*B^ν*volume.real (excess u s T κ R (K/(2*B^κ))) := by
  obtain ⟨r,hr,hc⟩ := h.cost hd hK
  obtain ⟨R,hR,h₁,h₂⟩ := hg _ hr
  have hr' := hr.1
  have hR' := hr'.trans_le h₁
  have hi : excess u s T κ r (K/2) ⊆ excess u s T κ R (K/(2*B^κ)) := by
    rintro t ⟨ht,x,hx⟩
    have hf := hl.density t (hs.trans ht.1.le)
    refine ⟨ht,x,lt_of_le_of_lt ?_ (hx.trans_le (setIntegral_mono_set hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg) (Eventually.of_forall (closedBall_subset_closedBall h₁))))⟩
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR'.le h₂ hk.le)
      (by positivity : 0 ≤ K/(2*B^κ))).trans_eq ?_
    rw [Real.mul_rpow (by linarith : 0 ≤ B) hr'.le]
    field_simp
  have hv := measureReal_mono (μ:=volume) hi (measure_ne_top_of_subset
    (s:=Ioo s T) (fun _ h => h.1) measure_Ioo_lt_top.ne)
  refine ⟨R,hR,hR', (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR'.le h₂ hν.le)
    hd.le).trans ?_⟩
  rw [Real.mul_rpow (by linarith : 0 ≤ B) hr'.le]
  have h₃ := hc.trans (mul_le_mul_of_nonneg_left hv hK.le)
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ B^ν)]

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
