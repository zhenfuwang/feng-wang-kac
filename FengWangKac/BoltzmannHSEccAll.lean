import FengWangKac.BoltzmannHSEccAlmost
import FengWangKac.BoltzmannHSLsHolder

/-! # Extension of the signed oscillation bound to every interior time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem sample_dist (hp : Probe r ψ) (hf : Integrable f) (hg : Integrable g)
    (x : Velocity) : |sample ψ f x-sample ψ g x| ≤ velocityL1 f g := by
  have hi := sample_int hf hp x
  have hj := sample_int hg hp x
  rw [sample,sample,← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub hj).abs (hf.sub hg).abs fun v => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp.bound _)

theorem flux_sample_continuous (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (ha : 0 < a) (hp : Probe r ψ) (x : Velocity) :
    ContinuousAt (fun z => sample ψ (flux b γ (u z)) x) a := by
  let L := Modulus.holderConstant b γ f D ν₀
  have he : Continuous (fun z : ℝ => L * |z-a|^(1-ν₀)) :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
      fun _ => Or.inr (sub_nonneg.mpr hu.le))
  have ht := he.tendsto a
  rw [sub_self,abs_zero,Real.zero_rpow (sub_pos.mpr hu).ne',mul_zero] at ht
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [le_mem_nhds ha] with z hz
  rw [Real.dist_eq]
  exact (sample_dist hp (flux_signal hl hz).integrable (flux_signal hl ha.le).integrable x).trans
    (Modulus.flux_holder hl hb hu hz ha.le)

theorem everywhere {Y : ℝ → ℝ} (ha : a ∈ Ioo t τ) (hc : ContinuousAt Y a)
    (hy : ∀ᵐ z ∂volume.restrict (Ioo t τ), Y z ≤ C) : Y a ≤ C := by
  by_contra! h
  have hz := (ae_restrict_iff' measurableSet_Ioo).mp hy
  rw [ae_iff] at hz
  have hm : {z | ¬(z ∈ Ioo t τ → Y z ≤ C)} ∈ 𝓝 a := by
    filter_upwards [isOpen_Ioo.mem_nhds ha,hc.eventually (lt_mem_nhds h)] with z h₁ h₂
    exact fun hn => not_le.mpr h₂ (hn h₁)
  exact (Measure.measure_pos_of_mem_nhds (volume : Measure ℝ) hm).ne' hz

theorem flat_flux (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hd : δ ∈ Ioc ν₀ (1/2))
    (hp : Parabolic u (X+5) δ C t τ) :
    ∃ N ≥ (0:ℝ), ∀ a ∈ Ioo t τ, Flat (flux b γ (u a)) X N radius (δ-ν₀) := by
  obtain ⟨N,hN,h₃⟩ := oscillation_ae hl hb hu hγ hX ht hτ hd hp
  refine ⟨_,div_nonneg hN unitArea_pos.le,fun a ha => ?_⟩
  suffices h : Oscillation (flux b γ (u a)) X N radius (δ-ν₀) from h.flat hN
  intro r hr x hx y hy hxy
  have hc := flux_sample_continuous hl hb (by linarith) (ht.trans_lt ha.1) (probe_cone hr.1)
  exact everywhere (Y := fun z => |sample (cone r) (flux b γ (u z)) x -
    sample (cone r) (flux b γ (u z)) y|) ha ((hc x).sub (hc y)).abs (h₃.mono fun _ ho => ho _ hr _ hx _ hy hxy)

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
