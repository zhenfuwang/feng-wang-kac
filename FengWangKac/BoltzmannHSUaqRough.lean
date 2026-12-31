import FengWangKac.BoltzmannHSUaqContinuity
import FengWangKac.BoltzmannHSLwvApproximation

/-! # Cutoff ordering for rough laws having only a weak Fisher bound -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
def FisherBound (h : Velocity → ℝ) (I : ℝ) : Prop :=
  ParticleFisherBound (tensorDensity (N := 1) h) I

theorem inverse_rough (hh : Density h) (hi : FisherBound h I) :
    InverseBound h (I^2) := by
  intro v
  obtain ⟨hu,hv⟩ := ParticleFI.at_center (tensorDensity_integrable hh.integrable)
    (ae_of_all _ fun _ => tensorDensity_nonneg hh.nonneg _) hi 0 v
  let E := MeasurableEquiv.funUnique (Fin 1) Velocity
  have hE : MeasurePreserving E volume volume := measurePreserving_funUnique _ _
  refine ⟨(hE.integrable_comp_emb E.measurableEmbedding).mp ?_,?_⟩
  · simp only [tensorDensity,Fin.prod_univ_one] at hu
    exact hu
  · rw [← hE.integral_comp']
    simp only [tensorDensity,Fin.prod_univ_one] at hv
    exact hv

def Approximable (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ h I, Density h → 0 ≤ I → FisherBound h I →
    ∃ g : ℕ → Velocity → ℝ,
      Tendsto (fun m => velocityL1 (g m) h) atTop (𝓝 0) ∧
      ∀ m, ∃ c D a A L, LogSlice (g m) c D a A L ∧
        information (g m) ≤ C * (1+I^2)

theorem approximable : ∃ C, Approximable C := by
  obtain ⟨C,hC,hh⟩ := ParticleFI.Marginal.smooth_law
  refine ⟨1+C,by linarith,fun h I hd hI hi => ?_⟩
  obtain ⟨g,hg,hq⟩ := hh h I hd hI hi
  refine ⟨g,hg,fun m => ?_⟩
  obtain ⟨c,D,a,A,L,hf,hb⟩ := hq m
  exact ⟨c,D,a,A,L,hf,hb.trans
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1+C) (by positivity))⟩

theorem Approximable.height (hp : Approximable C) (I : ℝ) : 1 ≤ C*(1+I^2) :=
  one_le_mul_of_one_le_of_one_le hp.1 (le_add_of_nonneg_right (sq_nonneg _))

theorem Approximable.cutoff (hp : Approximable C)
    (hh : Density h) (hI : 0 ≤ I) (hi : FisherBound h I)
    (hγ : VerySoft γ) (hκ : VerySoft κ) (h₀ : κ < γ) (hb : FirstMoment b)
    (ha : Admissible n h ϕ δ K M) (hK : 0 ≤ K) (hj : Tame n J)
    (hd : Affordable n γ δ ε (M+1) J) (hd' : Affordable n κ δ ε (M+1) J) (hm : m ≤ j) :
    flow (approximate b γ m) h (pull (kernel (n+1) δ) ϕ) -
      flow (approximate b γ j) h (pull (kernel (n+1) δ) ϕ) ≤
        coefficient (K+1)*(C*(1+I^2))*tailPrice b γ κ (fraction m) := by
  obtain ⟨g,hg,hq⟩ := hp.2 h I hh hI hi
  have he (i) : Density (g i) := by
    obtain ⟨_,_,_,_,_,hf,_⟩ := hq i
    exact density_slice hf
  have hu : UnitTest (pull (kernel (n+1) δ) ϕ) := ⟨ha.low.meas,ha.low.range⟩
  have ht (l) := flow_limit (approximate_bounded hb.folded hγ l) hu he hh hg
  refine le_of_tendsto ((ht m).sub (ht j)) ?_
  filter_upwards [ha.eventually hd.positive hh he hg] with i he'
  obtain ⟨_,_,_,_,_,hf,hb'⟩ := hq i
  exact flow_cutoff hf hγ hκ h₀ hb hb' (hp.height I) he' (by linarith) hj hd hd' hm

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
