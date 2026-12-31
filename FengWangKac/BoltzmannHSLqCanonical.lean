import FengWangKac.BoltzmannHSLqCompact

/-! # A jointly measurable choice of the distributional gradient -/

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



open ContinuousLinearMap
open scoped Convolution

theorem convolve_ae (hg : LocallyIntegrable g volume) :
    ∀ᵐ v ∂volume, Tendsto (fun n => convolve (Sharp.Sobolev.kernel n) g v) atTop (𝓝 (g v)) := by
  have he (n : ℕ) (v : Velocity) :
      convolve (Sharp.Sobolev.kernel n) g v = (Sharp.Sobolev.kernel n ⋆[lsmul ℝ ℝ, volume] g) v := by
    rw [convolution_lsmul_swap];rfl
  simp_rw [he]
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    (φ := Sharp.Sobolev.bump) tendsto_one_div_add_atTop_nhds_zero_nat ?_ hg
  filter_upwards with n
  change Sharp.Sobolev.radius n ≤ 2 * (Sharp.Sobolev.radius n / 2)
  linarith

/-- This Borel representative is defined by a fixed smoothing procedure,
including at times outside all prescribed exceptional sets. -/
def component (i : Fin 3) (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  2 * liminf (fun n => convolve (Bernstein.D (Higher.basis i) (Sharp.Sobolev.kernel n)) (amplitude f) v) atTop

def canonical (f : Velocity → ℝ) (v : Velocity) : Velocity :=
  WithLp.toLp 2 (fun i => component i f v)

theorem SobolevSlice.canonical_ae (hg : SobolevSlice f G) :
    canonical f =ᵐ[volume] G := by
  have he (i : Fin 3) : ∀ᵐ v ∂volume, component i f v = G v i := by
    have hd := hg.root (Higher.basis i)
    filter_upwards [convolve_ae hd.1] with v hv
    rw [component]
    simp_rw [fun n => hd.move (Sharp.Sobolev.regular n) (compact n) v]
    rw [hv.liminf_eq]
    simp [Higher.basis,EuclideanSpace.inner_single_right]
  filter_upwards [ae_all_iff.mpr he] with v hv
  ext i
  exact hv i

theorem component_meas (hu : Measurable (Function.uncurry u)) (i : Fin 3) :
    Measurable (fun z : ℝ × Velocity => component i (u z.1) z.2) := by
  apply measurable_const.mul
  apply Measurable.liminf
  intro n
  have hd := (Bernstein.smooth_D (Sharp.Sobolev.regular n) (Higher.basis i)).continuous.measurable
  have hm : Measurable (fun z : (ℝ × Velocity) × Velocity =>
      Bernstein.D (Higher.basis i) (Sharp.Sobolev.kernel n) (z.1.2-z.2) * √(u z.1.1 z.2)) :=
    (hd.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      (hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sqrt
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem canonical_meas (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry fun t => canonical (u t)) :=
  (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_lambda _ (component_meas hu))


theorem directional_congr {g' : Velocity → ℝ} (hg : WeakDerivative f g v)
    (he : g =ᵐ[volume] g') : WeakDerivative f g' v := by
  refine ⟨fun x => ?_,fun ψ hψ hc => ?_⟩
  · obtain ⟨s,hs,hi⟩ := hg.1 x
    exact ⟨s,hs,Integrable.congr hi (ae_restrict_of_ae he)⟩
  rw [hg.2 ψ hψ hc]
  exact congrArg Neg.neg (integral_congr_ae (he.mono fun x hx => congrArg (ψ x * ·) hx))

theorem SobolevSlice.replace (hg : SobolevSlice f G)
    (hm : Measurable H) (he : G =ᵐ[volume] H) : SobolevSlice f H := by
  refine ⟨hm,MemLp.ae_eq he hg.mem,fun p => directional_congr (hg.root p) ?_,
    fun p => directional_congr (hg.density p) ?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
  · filter_upwards [he] with x hx
    rw [hx]

theorem Scheme.Limit.canonical_slice {S : Scheme b γ f} (h : S.Limit φ u)
    (ht : 0 ≤ t) : SobolevSlice (u t) (canonical (u t)) := by
  obtain ⟨G,hG⟩ := h.sobolev ht
  apply hG.replace _ hG.canonical_ae.symm
  let ev : Velocity → ℝ × Velocity := fun v => (t,v)
  have hm : Measurable ev := measurable_const.prodMk measurable_id
  change Measurable ((Function.uncurry fun r => canonical (u r)) ∘ ev)
  exact (canonical_meas (u := u) h.joint).comp hm

end Continuation.Viscosity
end FengWangKac.Boltzmann
