idf_component_register(
    SRC_DIRS
        "src"
    INCLUDE_DIRS
        "."
)

target_compile_options(${COMPONENT_LIB} PRIVATE
    -Wno-unused-function
    -Wno-unused-variable
    -Wno-array-bounds
    -Wno-implicit-fallthrough
    -Wno-sign-compare
    -Wno-maybe-uninitialized
    -DRIGHTSHIFT_IS_SAR
    -DFAST_LSB_WORD_ACCESS
    -DNO_ZERO_LUT
    -fjump-tables
    -ftree-switch-conversion
    -O3
)
