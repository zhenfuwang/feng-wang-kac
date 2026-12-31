import FengWangKac.BoltzmannHessianWindows

/-! # Smooth approximation of every stopped logarithmic solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}

/-- A common Gaussian and logarithmic bound for the entire approximating
sequence, with the actual cutoff orbits and their initial mixtures. -/
structure Approx (b : Angular) (γ : ℝ) (hν : 0 < ν₀) (f : Velocity → ℝ)
    (T s c C A L : ℝ) (q : ℝ → Velocity → ℝ) (flows : ℕ → ℝ → Velocity → ℝ)
    (stops ε δ : ℕ → ℝ) : Prop where
  scale : s ∈ Ioc (0:ℝ) 1
  positive : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)
  mixture : ∀ n, δ n ∈ Ioc (0:ℝ) (1/2)
  vanishes : Tendsto δ atTop (𝓝 0)
  before : ∀ n, stops n ≤ T
  initial : ∀ n, flows n 0 = approximation f s (δ n)
  orbit : ∀ n, Orbit (tilted b (π/2) hν (positive n)) γ (flows n) (stops n) s
  window : ∀ n, Window (full (tilted b (π/2) hν (positive n)) γ)
    (flows n) (stops n) c C s A L
  limit : Converges flows stops q

theorem approximate (hu : LogSolution b γ u T c C a A L) (h₀ : u 0 = f)
    (hf : Datum f C' a' L') (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hT : 0 < T) :
    ∃ s c' K L₀ q flows stops ε δ, EqOn u q (Icc 0 T) ∧
    Approx b γ hb.exponent.1 f T s c' K (L'+1) L₀ q flows stops ε δ := by
  let B := max C C' + 1
  have hB : C < B := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hB' : C' < B := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  obtain ⟨s,hs,c',_,K,_,L₀,ε₀,he,δ₀,hd,hh⟩ := smooth_windows hf hb hγ hB' hT zero_lt_one
  choose flows stops ht hi ho hw hc using
    (fun n => hh _ (stepSize_range he n) _ (stepSize_range hd.1 n))
  have hk := tilt_limit b (π/2) γ hb.exponent.1 (fun n => (stepSize_range he n).1)
    (stepSize_limit ε₀)
  obtain ⟨φ,τ,q,hφ,hτ,hl,h,hq⟩ := Appendix.extract hw hk hb.folded hγ ht
  have hw' := fun n => hw (φ n)
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hinit (v) : Tendsto (fun n => flows n 0 v) atTop (𝓝 (f v)) := by
    simp_rw [hi]
    exact initial_limit hf (Ioc_subset_Icc_self hs') hd.1 v
  have he' := h.initial hw' (fun v => (hinit v).comp hφ.tendsto_atTop)
  have hid (t) (ht : t ∈ Icc 0 τ) : u t = q t :=
    regular_unique (restrict_solution hu hτ) hq hb.folded hγ (h₀.trans he'.symm) ht
  have hτ' : τ = T := by
    have hre := h.reaches hw' (hk.subseq hφ) hb.folded hγ hl (fun n => hc (φ n))
    refine hτ.2.eq_or_lt.resolve_right fun ht => no_contact hB ?_ (hre ht)
    rw [← hid τ (right_mem_Icc.mpr hq.time)]
    have hg := (hu.slice τ hτ).bounds
    exact fun v => (hg.upper v).trans (bell_cap hg.upper_pos.le hg.decay.le v)
  subst τ
  refine ⟨s,c',K,L₀,q,flows ∘ φ,stops ∘ φ,stepSize ε₀ ∘ φ,stepSize δ₀ ∘ φ,
    fun t ht => hid t ht,hs',fun n => (stepSize_range he (φ n)).1,
    (stepSize_limit ε₀).comp hφ.tendsto_atTop,?_,(stepSize_limit δ₀).comp hφ.tendsto_atTop,
    fun n => ht (φ n),fun n => hi (φ n),fun n => ho (φ n),hw',h⟩
  exact fun n => Ioc_subset_Ioc_right hd.2 (stepSize_range hd.1 (φ n))

end Fisher.Hessian
end FengWangKac.Boltzmann
