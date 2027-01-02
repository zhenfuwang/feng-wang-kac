import FengWangKac.BoltzmannTransversePeakAngular
import FengWangKac.BoltzmannTransversePeakAverage

/-! # From a discrete deficit estimate to the singular angular integral -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

theorem slot_disjoint (hr : 0 < r) (n : ℕ) :
    Pairwise (fun i j : Fin n => Disjoint (slot r i) (slot r j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have hn := count i
  have hp : 0 < r/n/2 := by positivity
  rcases lt_or_gt_of_ne hij with h|h
  · linarith only [separated hr h hi hj,hp]
  linarith only [separated hr h hj hi,hp]

theorem quadrature (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < r) (he : 2*r ≤ π/2)
    (hu : Integrable u₃ (angleMeasure b)) (hp : ∀ s, FoldAngle s → 0 ≤ u₃ s)
    (hn : 0 < (n:ℝ)) (h : ∀ θ : Fin n → ℝ, (∀ i, θ i ∈ slot r i) → n*F ≤ ∑ i, u₃ (θ i)) :
    bandCost l 1 ν₀ * r^(-ν₀) / 2 * F ≤ ∫ s, u₃ s ∂angleMeasure b := by
  choose θ hθ hsum using fun i : Fin n => pick hb hr he hu hp i
  have hh := hb.lower_pos
  have ha := mul_le_mul_of_nonneg_left (h θ hθ)
    (by unfold portion; positivity : 0 ≤ portion l r ν₀ n)
  rw [← mul_assoc,portion_eq hr hn,Finset.mul_sum] at ha
  have hi := ha.trans (Finset.sum_le_sum (fun i _ => hsum i))
  rw [← integral_iUnion_fintype (s := slot (n := n) r) (fun i => measurableSet_Ioc)
    (slot_disjoint hr n) (fun i => hu.integrableOn)] at hi
  exact hi.trans (setIntegral_le_integral hu ((angleMeasure_range hb.folded).mono fun s hs => hp s hs))

theorem collision (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j 0) (hr : 0 < r) (he : 2*r ≤ π/2)
    (hW : X^3 * Morrey.mass x (region M X r) f ≤ threshold M B j * f x*r^3) :
    2*softQ b γ f x ≤ 4*(f x*loss γ f x)*b.betaTwo -
      (bandCost l 1 ν₀ * r^(-ν₀) / 2) * (f x/4/(M*X)^3) := by
  obtain ⟨n,hn,hw⟩ := resolution hf.density hf.continuous x (region M X r) hr hg.radius
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ x
  have hx := angleMeasure_expected b
  let F := 4*(f x*loss γ f x)
  let U := fun s => F*sin s^2 - Decay.angularDrift γ f x s
  have hu : Integrable U (angleMeasure b) := (hx.integrable.const_mul F).sub' hi
  have ht (s : ℝ) (hs : FoldAngle s) : deficit γ f x s ≤ U s :=
    le_sub_comm.mpr (drift hγ hs hf.density hf.continuous hm)
  have hp (s : ℝ) (hs : FoldAngle s) := (deficit_nonneg γ hf.density hm s).trans (ht s hs)
  have hl := quadrature hb hr he hu hp hn (F := f x/4/(M*X)^3) (fun θ hθ =>
    (mean hf.density hf.continuous hm hg hγ hr he hW hn hθ hw).trans
      (Finset.sum_le_sum fun i _ => ht _ (folded hr he (hθ i))))
  unfold U at hl
  rw [integral_sub (hx.integrable.const_mul F) hi,integral_const_mul] at hl
  have hy := hf.density.pos x
  have hh : 0 ≤ loss γ f x := integral_nonneg (fun _ => (hf.density.pos _).le)
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact (le_sub_comm.mp hl).trans (sub_le_sub
    (mul_le_mul_of_nonneg_left hx.le (by unfold F; positivity)) le_rfl)

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
