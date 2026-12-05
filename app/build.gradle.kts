import java.util.Properties

plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
    id("org.jetbrains.kotlin.plugin.compose")
}

// Release signing is optional: copy keystore.properties.example to
// keystore.properties (see docs/PUBLISHING.md). Without it, release builds
// are left unsigned. The Release workflow gives the same four values in
// the environment instead, where a password needs no escaping.
val keystoreProps = Properties().apply {
    val f = rootProject.file("keystore.properties")
    if (f.exists()) f.inputStream().use { load(it) }
    for ((key, variable) in listOf(
        "storeFile" to "RELEASE_KEYSTORE_FILE",
        "storePassword" to "RELEASE_KEYSTORE_PASSWORD",
        "keyAlias" to "RELEASE_KEY_ALIAS",
        "keyPassword" to "RELEASE_KEY_PASSWORD",
    )) {
        System.getenv(variable)?.takeIf { it.isNotEmpty() }?.let { setProperty(key, it) }
    }
}

// The version comes from git: a release is a tag such as v1.2.3 (see
// docs/PUBLISHING.md), which gives the name 1.2.3 and the code 10203. A
// build some commits after a tag is named for it, as 1.2.3+4.gabc1234,
// and keeps its code. With no tag in reach (a shallow clone, a source
// archive, no git) the version is the one written here.
val fallbackVersion = "0.1.0"
val describedVersion: String = runCatching {
    providers.exec {
        commandLine("git", "describe", "--tags", "--long", "--match", "v[0-9]*")
        isIgnoreExitValue = true
    }.standardOutput.asText.get().trim()
}.getOrDefault("")
val versionMatch = Regex("v(\\d+)\\.(\\d+)\\.(\\d+)-(\\d+)-g([0-9a-f]+)").matchEntire(describedVersion)
val versionParts: List<Int> = versionMatch?.groupValues?.subList(1, 4)?.map { it.toInt() }
    ?: fallbackVersion.split(".").map { it.toInt() }
val commitsSinceTag = versionMatch?.groupValues?.get(4)?.toInt() ?: 0
val appVersionName = versionParts.joinToString(".") +
    if (commitsSinceTag > 0) "+$commitsSinceTag.g${versionMatch!!.groupValues[5]}" else ""
val appVersionCode = versionParts[0] * 10000 + versionParts[1] * 100 + versionParts[2]

android {
    namespace = "dev.binaryinfinity.puzzles"
    compileSdk = 36

    defaultConfig {
        applicationId = "dev.binaryinfinity.puzzles"
        minSdk = 26
        targetSdk = 36
        versionCode = appVersionCode
        versionName = appVersionName
        testInstrumentationRunner = "androidx.test.runner.AndroidJUnitRunner"

        externalNativeBuild {
            cmake {
                arguments += listOf("-DANDROID_STL=none")
                cFlags += listOf("-O2")
            }
        }
    }

    externalNativeBuild {
        cmake {
            path = file("src/main/cpp/CMakeLists.txt")
            version = "3.22.1"
        }
    }

    signingConfigs {
        if (keystoreProps.containsKey("storeFile")) {
            create("release") {
                storeFile = rootProject.file(keystoreProps.getProperty("storeFile"))
                storePassword = keystoreProps.getProperty("storePassword")
                keyAlias = keystoreProps.getProperty("keyAlias")
                keyPassword = keystoreProps.getProperty("keyPassword")
            }
        }
    }

    buildTypes {
        debug {
            applicationIdSuffix = ".debug"
            versionNameSuffix = "-debug"
        }
        release {
            isMinifyEnabled = true
            isShrinkResources = true
            proguardFiles(getDefaultProguardFile("proguard-android-optimize.txt"), "proguard-rules.pro")
            signingConfig = signingConfigs.findByName("release")
            ndk {
                debugSymbolLevel = "SYMBOL_TABLE"
            }
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }

    buildFeatures {
        compose = true
        buildConfig = true
    }

    packaging {
        jniLibs {
            // The puzzle generator is an executable shipped as
            // libpuzzlesgen.so; it must be extracted to disk to be run.
            useLegacyPackaging = true
        }
    }

    sourceSets {
        getByName("main").kotlin.srcDir("src/main/kotlin")
        getByName("test").kotlin.srcDir("src/test/kotlin")
        getByName("androidTest").kotlin.srcDir("src/androidTest/kotlin")
    }
}

kotlin {
    jvmToolchain(17)
}

dependencies {
    val composeBom = platform("androidx.compose:compose-bom:2025.10.00")
    implementation(composeBom)
    implementation("androidx.core:core-ktx:1.17.0")
    implementation("androidx.activity:activity-compose:1.11.0")
    implementation("androidx.lifecycle:lifecycle-runtime-compose:2.9.4")
    implementation("androidx.compose.material3:material3")
    implementation("androidx.compose.material:material-icons-extended")
    implementation("androidx.compose.ui:ui")
    implementation("androidx.compose.ui:ui-tooling-preview")
    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:1.11.0")
    debugImplementation("androidx.compose.ui:ui-tooling")
    debugImplementation("androidx.compose.ui:ui-test-manifest")

    testImplementation("junit:junit:4.13.2")

    androidTestImplementation(composeBom)
    androidTestImplementation("androidx.compose.ui:ui-test-junit4")
    androidTestImplementation("androidx.test.ext:junit:1.3.0")
    androidTestImplementation("androidx.test:runner:1.7.0")
    androidTestImplementation("androidx.test:rules:1.7.0")
}
