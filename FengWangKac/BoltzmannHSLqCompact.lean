import FengWangKac.BoltzmannHSLqUnique

/-! # Weak gradient compactness at every time for the vanishing angular perturbations -/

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



namespace Scheme
variable (S : Scheme b γ f)

def gradients (φ : ℕ → ℕ) (t : ℝ) (n : ℕ) : Velocity → Velocity :=
  halfGradient (S.path (φ n) t)

theorem gradients_mem (ht : 0 ≤ t) (n : ℕ) :
    MemLp (S.gradients φ t n) 2 volume := by
  obtain ⟨_,_,_,_,_,h⟩ := S.slice (φ n) ht
  exact half_mem h

theorem gradients_sq (ht : 0 ≤ t) (n : ℕ) :
    (∫ v, ‖S.gradients φ t n v‖^2) = Fisher.information (S.path (φ n) t) := by
  obtain ⟨_,_,_,_,_,h⟩ := S.slice (φ n) ht
  exact half_integral h

theorem gradients_bound (ht : 0 ≤ t) (n : ℕ) :
    (∫ v, ‖S.gradients φ t n v‖^2) ≤ Fisher.information f :=
  (S.gradients_sq ht n).trans_le (S.information (φ n) ht)

theorem diss_eq (ht : 0 ≤ t) (n : ℕ) :
    center (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) t) (S.gradients φ t n) =
      ENNReal.ofReal (Fisher.Center.diss (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) t)) := by
  obtain ⟨_,_,_,_,_,h⟩ := S.slice (φ n) ht
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular (φ n)
  exact center_eq h hb.folded (S.kinetic _)

namespace Limit
variable {S} (h : S.Limit φ u)
include h

theorem extract (ht : 0 ≤ t) (hu : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ G, SobolevSlice (u t) G ∧ Weak volume 𝒰 (S.gradients φ t) G := by
  obtain ⟨G,hG,hg⟩ := Weak.extract 𝒰 (S.gradients_mem (φ := φ) ht) (S.gradients_bound ht)
  exact ⟨G,sobolev_of_weak hu (fun n => S.slice (φ n) ht)
    (h.density t ht) (h.strong t ht) hG hg,hg⟩

theorem sobolev (ht : 0 ≤ t) : ∃ G, SobolevSlice (u t) G :=
  (h.extract ht (Ultrafilter.of_le atTop)).imp fun _ hc => hc.1

theorem weak_gradient (ht : 0 ≤ t) (hg : SobolevSlice (u t) G) (hu : (𝒰 : Filter ℕ) ≤ atTop) :
    Weak volume 𝒰 (S.gradients φ t) G := by
  obtain ⟨H,hH,hw⟩ := h.extract ht hu
  exact hw.replace (hH.unique hg)

theorem information_lsc (ht : 0 ≤ t) (hg : SobolevSlice (u t) G) :
    squareIntegral volume G ≤
      liminf (fun n => ENNReal.ofReal (Fisher.information (S.path (φ n) t))) atTop := by
  apply lower_of_ultra
  intro 𝒰 hu K hk
  apply (h.weak_gradient ht hg hu).square_le
  filter_upwards [hk] with n hn
  rw [squareIntegral_eq (S.gradients_mem ht n),S.gradients_sq ht n]
  exact hn

theorem positive_ae (ht : 0 ≤ t) : ∀ᵐ v ∂volume, 0 < u t v := by
  obtain ⟨c,hc,A,_,hb⟩ := Partial.scheme_floor S ht
  filter_upwards [h.pointwise t ht] with v hv
  have hs : 0 < bell c A v := mul_pos hc (Real.exp_pos _)
  exact hs.trans_le (ge_of_tendsto' hv fun n => hb (φ n) t (right_mem_Icc.mpr ht) v)

theorem varying (ht : 0 ≤ t) :
    Varying volume (fun n => S.path (φ n) t) (u t) := by
  refine ⟨fun n => ?_,(h.density t ht).measurable,h.pointwise t ht⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  exact hs.continuous.measurable

end Limit
end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
