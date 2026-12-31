import FengWangKac.BoltzmannHSUpBranch

/-! # Terminal lower bound on the essential peaks at every preceding time -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity

theorem FiniteLife.lower (he : FiniteLife b γ f T)
    (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hα : 0 < α) (ha : γ+α = -2) :
    ∃ R > (0:ℝ), ∀ s ∈ Ioo 0 T, ∀ M > (0:ℝ),
      (∀ v, branch b γ f s v ≤ M) → M^(-α) ≤ R*(T-s) := by
  obtain ⟨P,hP,hp⟩ := max_slope hb hγ hα ha (Fisher.cubicCap f)
  refine ⟨α*(P+1/2),by positivity,fun s hs M hM hm => ?_⟩
  by_contra! hlt
  obtain ⟨t,ht,v,hv⟩ := he.hit hf hb hγ hs hα (sub_pos.mpr hlt)
  obtain ⟨hi,_,_,_,_,_,hu⟩ := he.before hb.folded hγ ⟨hs.1.trans ht.1,ht.2⟩
  have hc (r) (hr : r ∈ Icc 0 t) :
      Expected volume (fun w => branch b γ f r w^3) (Fisher.cubicCap f) := by
    have hh := Fisher.regular_cubic hu hb hγ hg hd hr
    rwa [hi] at hh
  have hz := inverse_shift hu hb.folded hγ hα hP (fun r hr => hp (hu.slice r hr) (hc r hr))
    ⟨hs.1.le,ht.1.le⟩ hm v
  linarith only [hv,hz,mul_lt_mul_of_pos_left ht.2 (by positivity : 0 < α*(P+1/2))]

/-- All stages approaching the first singularity have large essential
velocity peaks. The same lower bound holds eventually at each such fixed
time for the full sequence of regular approximations. -/
theorem blowup (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : S.Limit φ u) (ht : IsLeast (singular u) T) :
    ∃ R > (0:ℝ), ∀ s ∈ Ioo 0 T, ∀ M > (0:ℝ), R*(T-s) < M^(γ+2) →
      (¬∀ᵐ v, u s v ≤ M) ∧ (∀ᶠ n in atTop, ∃ v, M < S.path n s v) := by
  have he : FiniteLife b γ f T := (first_iff hf H hb h).mp ht
  obtain ⟨R,hR,hr⟩ := he.lower hf hb H.soft hg hd (show 0 < -(γ+2) by linarith [S.below])
    (by ring)
  rw [neg_neg] at hr
  refine ⟨R,hR,fun s hs M hM hm => ?_⟩
  obtain ⟨hi,_,_,_,_,_,hq⟩ := he.before hb.folded H.soft hs
  have hn : ¬∀ v, branch b γ f s v ≤ M := fun hx => hm.not_ge (hr s hs M hM hx)
  have hs' := right_mem_Icc.mpr hs.1.le
  refine ⟨fun hx => hn (h.transfer hq hi hs' hx),?_⟩
  have hf' : ¬∃ᶠ n in atTop, ∀ v, S.path n s v ≤ M :=
    fun hh => hn (scheme_transfer S hq hi hs' hh)
  simpa only [not_forall,not_le] using not_frequently.mp hf'

end FengWangKac.Boltzmann.Continuation.Partial
