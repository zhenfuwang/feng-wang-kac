import FengWangKac.BoltzmannHSEarDual

/-! # Compact maxima and monotonicity across larger spatial scales -/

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

def height (X : ℝ) (ψ f : Velocity → ℝ) :=
  sSup (Set.range (tapered X ψ f))

theorem exists_top (hf : Density f) (hp : Probe r ψ) (hX : 1 ≤ X) :
    ∃ x, Top X ψ f x := by
  have ht : Continuous (tapered X ψ f) :=
    ((loc_cont X).pow 3).mul (hp.sample_cont hf)
  obtain ⟨x,hx,hT⟩ := (isCompact_closedBall (0:Velocity) X).exists_isMaxOn
    ⟨0,mem_closedBall_self (zero_le_one.trans hX)⟩ ht.continuousOn
  refine ⟨x,by simpa only [mem_closedBall,dist_zero_right] using hx,fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ X
  · exact hT (mem_closedBall.mpr (by rwa [dist_zero_right]))
  let z := X • (pole:Velocity)
  have hz : ‖z‖ = X := by
    simp [z,norm_smul,abs_of_nonneg (zero_le_one.trans hX)]
  have hh := hT (show z ∈ closedBall (0:Velocity) X from
    mem_closedBall.mpr (by rw [dist_zero_right,hz]))
  exact (show tapered X ψ f y = tapered X ψ f z by
    simp [tapered,gate,loc_zero (le_of_not_ge hy),loc_zero hz.ge]).trans_le hh

theorem Top.height_eq (hx : Top X ψ f x) :
    height X ψ f = tapered X ψ f x :=
  (show IsGreatest (Set.range (tapered X ψ f)) (tapered X ψ f x) from
    ⟨mem_range_self _,by rintro _ ⟨y,rfl⟩; exact hx.maximal y⟩).csSup_eq

theorem at_height (hf : Density f) (hp : Probe r ψ) (hX : 1 ≤ X) (x : Velocity) :
    tapered X ψ f x ≤ height X ψ f := by
  obtain ⟨y,hy⟩ := exists_top hf hp hX
  exact (hy.maximal x).trans_eq hy.height_eq.symm

theorem height_nn (hf : Density f) (hp : Probe r ψ) (hX : 1 ≤ X) : 0 ≤ height X ψ f := by
  obtain ⟨_,hx⟩ := exists_top hf hp hX
  exact (top_nn hx).trans_eq hx.height_eq.symm

theorem height_le (hf : Density f) (hp : Probe r ψ) (hX : 1 ≤ X)
    (hh : ∀ x, tapered X ψ f x ≤ M) : height X ψ f ≤ M := by
  obtain ⟨_,hx⟩ := exists_top hf hp hX
  exact hx.height_eq.trans_le (hh _)

theorem height_unit (hf : Density f) (hp : Probe r ψ) (hX : 1 ≤ X) :
    height X ψ f ≤ 1 := by
  refine height_le hf hp hX fun x => ?_
  exact (le_abs_self _).trans (by
    rw [tapered,abs_mul,abs_of_nonneg (gate_nn _ _)]
    exact mul_le_one₀ (gate_le _ _) (abs_nonneg _) (sample_unit hf hp _))

theorem height_mono (hf : Density f) (hr : 0 < r) (hs : r ≤ s)
    (hX : 1 ≤ X) (hY : X ≤ Y) :
    height X (cone r) f ≤ height Y (cone s) f := by
  have hs' := hr.trans_le hs
  refine height_le hf (probe_cone hr) hX fun x => le_trans ?_
    (at_height hf (probe_cone hs') (hX.trans hY) x)
  apply mul_le_mul _ _ (sample_nn hf hr x) (gate_nn _ _)
  · exact pow_le_pow_left₀ (loc_mem _ _).1 (max_le_max le_rfl
      (min_le_min le_rfl (sub_le_sub hY le_rfl))) _
  refine integral_mono ((probe_cone hr).int hf x) ((probe_cone hs').int hf x) fun v => ?_
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (sub_le_sub le_rfl (div_le_div_of_nonneg_left (norm_nonneg _) hr hs))) (hf.nonneg _)

theorem cap_of_height (hf : Density f) (hr : 0 < r)
    (hX : 1 ≤ X) (hm : height X (cone r) f ≤ Z) (hz : B*r^2*(√r)^3 ≤ Z) :
    Cap f X r B Z :=
  ⟨hr,(height_nn hf (probe_cone hr) hX).trans hm,
    fun y => (at_height hf (probe_cone hr) hX y).trans hm,hz⟩

theorem height_ball (hf : Density f) (hr : 0 < r) (hX : 1 ≤ X)
    (hx : ‖x‖ ≤ X-1) :
    (∫ v in closedBall x r, f v) ≤ 2*height X (cone (2*r)) f := by
  have hh := at_height hf (probe_cone (by positivity : 0 < 2*r)) hX x
  rw [tapered,gate,loc_one hx,one_pow,one_mul] at hh
  exact (below_cone hf (by positivity : 0 < 2*r) le_rfl x).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
