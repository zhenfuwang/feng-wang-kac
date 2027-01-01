import FengWangKac.BoltzmannMassLeftIterate
import FengWangKac.BoltzmannSuperlevelTemporal

/-! # Regularity from any finite arithmetic mean of the backward concentration costs -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem local_of_average (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (ht : s < T)
    (hb' : b₁ < 1) (h : Average u (-γ-2) b₁ s T) :
    LocallyBounded u T := by
  obtain ⟨P₂,hp⟩ := MassTime.choose S.soft hb.exponent.1 rfl
    (by linarith : ν₀ < -γ-2) (by linarith : (1+b₁)/2 < 1)
  have he : 0 < (P₂.p-(-γ-2-ν₀))/2 := by linarith only [P₂.gain]
  obtain ⟨K,hK⟩ := Left.sparse_gain (version_limit hl) (fun _ hy => version_density hl hy)
    hb P₂ hs ht (by linarith only [hp] : b₁ < 2*P₂.q-1) he.le ((h.sparse he).version hl hs)
  have ht' := hs.trans_lt ht
  exact (Superlevel.regular_power_iff hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) ht').mpr
    ⟨_,by linarith only [P₂.gain,MassTime.index P₂],K,RightPeak.congr hK (version_eq hl ht'.le)⟩

def Test (u : ℝ → Velocity → ℝ) (A T : ℝ) :=
  ∃ b₁ ∈ Ico A (1:ℝ), ∃ s ∈ Ico (0:ℝ) T, Average u A b₁ s T

theorem of_witness (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < T)
    (ha : A ∈ Ioo (0:ℝ) 1) (he : 0 < ε)
    (h : Witness u A s T ε Z₁) : Test u A T := by
  have hc := MassTime.lower_pos
  have hk : 0 < ε / MassTime.lower^A := by positivity
  refine ⟨A,⟨le_refl _,ha.2⟩,s,⟨hs,ht⟩,_,hk,fun _ => ε / MassTime.lower^A,
    fun _ => hk.le,fun _ => weak_budget hl hs ha.1 h (radius_pos _),fun n => ?_⟩
  simp [mul_comm]

theorem regular (hl : S.Limit φ u) (ht : 0 < T) (ha : A ∈ Ioo (0:ℝ) 1)
    (h : LocallyBounded u T) : Test u A T := by
  obtain ⟨d,hd,M,hM,hh⟩ := h
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht (sub_lt_self _ hd))
  have hd' := sub_pos.mpr hs'
  apply of_witness hl (max_lt_iff.mp hs).1.le hs' ha (by positivity : 0 < M^A*(T-s))
    (Z₁ := fun _ => M)
  refine ⟨measurable_const,fun _ => hM,?_,?_⟩
  · intro L hL
    by_cases hx : L < M^A
    · simpa [hx,Real.volume_real_Ioc_of_le hs'.le] using
        mul_le_mul_of_nonneg_right hx.le hd'.le
    simp [hx]
    positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  apply hh
  rw [mem_ball,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
  linarith only [ht'.1,(max_lt_iff.mp hs).2]

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
